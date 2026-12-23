"""Produce the certificates for every system of the 27-input proof.

  certify27.py list            write certs27/systems.json from the searches
  certify27.py run i/m         certify the systems with index = i mod m
  certify27.py pack            write bounds27.jsonl.gz

Sources: layouts27/<root>.json and layouts27/s1.partial.json (minimum-four
systems), the two systems for a root in a lone D4, and tree27/*.jsonl (the
singleton-root case trees), with tree27_v3/*.jsonl for the layouts run in
pieces.
"""
import glob
import gzip
import hashlib
import json
import sys
import time
from pathlib import Path

HERE = Path(__file__).parent
OUT = HERE/'certs27'
N = 27


def name_of(key):
    return hashlib.sha1(json.dumps(key).encode()).hexdigest()[:16]


def systems():
    seen, out = set(), []

    def add(marks, minimum, cap, exclude):
        key = [list(marks), minimum, cap, list(exclude)]
        if json.dumps(key) not in seen:
            seen.add(json.dumps(key))
            out.append(key)
    for f in sorted(glob.glob(str(HERE/'layouts27'/'*.json'))):
        data = json.loads(Path(f).read_text())
        if f.endswith('s1.json') and (HERE/'layouts27'/'s1.partial.json').exists():
            continue
        for marks, cap in data['plans']:
            add(marks, 4, cap, [])
    add(['d4', 'w6'], 6, None, [])
    add(['d4'], 6, None, ['free6'])
    # A layout run in pieces (refine_part.py) replaces its unfinished single run.
    pieces = sorted(glob.glob(str(HERE/'tree27_v3'/'*.jsonl')))
    redone = {Path(f).name.split('__')[0] for f in pieces}
    single = [f for f in sorted(glob.glob(str(HERE/'tree27'/'*.jsonl'))) if Path(f).stem not in redone]
    for f in single+pieces:
        for line in open(f):
            row = json.loads(line)
            if row.get('ok') and 'system' in row:
                s = row['system']
                add(s['marks'], s['minimum'], None, s['exclude'])
    return out


def run(i, m):
    from explore import build
    from prover import Prover
    todo = json.loads((OUT/'systems.json').read_text())
    for j, key in enumerate(todo):
        if j % m != i:
            continue
        dest = OUT/(name_of(key)+'.json')
        if dest.exists():
            continue
        marks, minimum, cap, exclude = key
        t = time.time()
        s = build(N, tuple(marks), minimum, tuple(exclude))
        p = Prover(N, tuple(marks), minimum, s)
        proofs = p.certificate(cap)
        if proofs is None:
            print(json.dumps(dict(failed=key, notes=sorted(set(p.note.values())))), flush=True)
            continue
        tmp = dest.with_suffix('.tmp')
        tmp.write_text(json.dumps(key+[proofs], separators=(',', ':')))
        tmp.replace(dest)
        print(json.dumps(dict(done=key, dim=s.dim, repairs=p.repairs, seconds=round(time.time()-t, 1))), flush=True)


def pack():
    todo = json.loads((OUT/'systems.json').read_text())
    missing = [key for key in todo if not (OUT/(name_of(key)+'.json')).exists()]
    if missing:
        raise SystemExit(f'{len(missing)} systems have no certificate yet, e.g. {missing[0]}')
    with gzip.open(HERE/'bounds27.jsonl.gz', 'wt') as f:
        for key in todo:
            f.write((OUT/(name_of(key)+'.json')).read_text()+'\n')
    print('packed', len(todo), 'systems')


if __name__ == '__main__':
    OUT.mkdir(exist_ok=True)
    if sys.argv[1] == 'list':
        todo = systems()
        (OUT/'systems.json').write_text(json.dumps(todo))
        print(len(todo), 'systems')
    elif sys.argv[1] == 'run':
        i, m = map(int, sys.argv[2].split('/'))
        run(i, m)
    elif sys.argv[1] == 'pack':
        pack()
