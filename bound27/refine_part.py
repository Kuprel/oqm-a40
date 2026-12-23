"""Run one independent piece of a layout's case tree (refine27.py), so that the
pieces of a large layout can run side by side.

  refine_part.py list n layout [layout ...]    print the pieces, one a line
  refine_part.py run n layout piece dest       certify one piece, write dest/<layout>__<piece>.jsonl

Pieces: none, free, or the name of a pattern design. The direct system is
assumed to have failed already. A finished piece is not run again.
"""
import json
import sys
import time
from pathlib import Path

from split_bounds import block_size
from tree import HITS, merged, pattern_node, patterns


def pieces(n, others):
    if any(b not in HITS for b in others):
        raise ValueError('no meeting patterns for some block')
    out = {'none': None}
    if 6+sum(map(block_size, others)) <= n+1:
        out['free'] = ('w6',)+merged(others)
    for pat in patterns(others):
        marks, needed = pattern_node(others, pat)
        if needed <= n+1:
            out[marks[0]] = marks
    return out


def finished(path):
    return path.exists() and any('"complete": true' in line for line in path.open())


def run(n, others, piece, dest):
    path = Path(dest)/('_'.join(others)+'__'+piece+'.jsonl')
    if finished(path):
        return
    from extend import certifies, grow
    t = time.time()
    with path.open('w') as f:
        def log(row):
            print(json.dumps(row), file=f, flush=True)

        def system(case, marks, exclude):
            start = time.time()
            ok, dim = certifies(n, marks, exclude)
            log(dict(layout=others, case=case, system=dict(marks=marks, minimum=6, exclude=exclude),
                     dim=dim, ok=ok, seconds=round(time.time()-start, 1)))
            return ok
        base = ('s1',)+merged(others)
        if piece == 'none':
            good = system('none', base, ('no6',))
            if not good:
                good = system('none, and no weight-six word in the unmarked sites', base, ('no6', 'free6'))
                if n-1-sum(map(block_size, others)) >= 6:
                    good &= system('none, with a weight-six word in the unmarked sites', base+('w6',), ('no6',))
        else:
            log(dict(layout=others, case=piece))
            good = grow(n, pieces(n, others)[piece], log, free=piece == 'free' and bool(others))
        log(dict(layout=others, piece=piece, complete=good, seconds=round(time.time()-t, 1)))


if __name__ == '__main__':
    n = int(sys.argv[2])
    if sys.argv[1] == 'list':
        for spec in sys.argv[3:]:
            for piece in pieces(n, tuple(spec.split(','))):
                print(spec, piece)
    else:
        run(n, tuple(sys.argv[3].split(',')), sys.argv[4], sys.argv[5])
