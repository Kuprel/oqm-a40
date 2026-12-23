"""Case trees for singleton-root layouts that have no direct certificate.

For a layout (the multiset of tetrad blocks away from a singleton root):

  direct  every block marked; if this certifies, nothing more is needed.

Otherwise the layout is split by the words of weight six through the root:

  none    there is no such word. If that system fails it is split again:
          no weight-six word at all inside the unmarked sites, or one such
          word, which is then marked.
  free    there is such a word, and no such word meets a block. The tree is
          grown from one marked word (extend.grow with free=True).
  c...    some such word meets blocks in the given pattern. The tree is grown
          from that word and the blocks it meets.

Every line of output is one JSON object. Lines with "system" are the systems
that make up the proof for the layout; the last line says whether all of them
certified.

Usage: refine27.py n layout [layout ...]     a layout is d4,d4,e5 or - for none
"""
from collections import Counter
import json
import sys
import time

from extend import certifies, grow
from split_bounds import block_size
from tree import HITS, merged, pattern_node, patterns


def refine(n, others, log):
    sites = sum(map(block_size, others))
    base = ('s1',)+merged(others)

    def system(case, marks, exclude):
        t = time.time()
        ok, dim = certifies(n, marks, exclude)
        log(dict(layout=others, case=case, system=dict(marks=marks, minimum=6, exclude=exclude),
                 dim=dim, ok=ok, seconds=round(time.time()-t, 1)))
        return ok

    if system('direct', base, ()):
        return True
    unknown = [b for b in others if b not in HITS]
    if unknown:
        log(dict(layout=others, stop='no meeting patterns listed for '+','.join(sorted(set(unknown)))))
        return False
    good = True
    if not system('none', base, ('no6',)):
        good &= system('none, and no weight-six word in the unmarked sites', base, ('no6', 'free6'))
        if n+1-1-sites >= 6:
            good &= system('none, with a weight-six word in the unmarked sites', base+('w6',), ('no6',))
    if 6+sites <= n+1:
        log(dict(layout=others, case='free'))
        good &= grow(n, ('w6',)+merged(others), log, free=bool(others))
    for pat in patterns(others):
        marks, needed = pattern_node(others, pat)
        if needed > n+1:
            continue
        log(dict(layout=others, case=marks[0]))
        good &= grow(n, marks, log)
    return good


if __name__ == '__main__':
    n = int(sys.argv[1])
    for spec in sys.argv[2:]:
        others = tuple(x for x in spec.split(',') if x and x != '-')

        def log(row):
            print(json.dumps(row), flush=True)
        t = time.time()
        try:
            done = refine(n, others, log)
        except Exception as e:
            log(dict(layout=others, error=repr(e)))
            raise
        log(dict(layout=others, complete=done, seconds=round(time.time()-t, 1)))
