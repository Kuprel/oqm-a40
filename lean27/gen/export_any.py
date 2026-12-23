"""Export the 23- or 25-input systems and certificates as JSON for Bound27.Load.

Usage: python3 -B gen/export_any.py <set> <index> <out.json>
  set 23: ../research/bounds.json, entry [n, marks, minimum, cap, proofs]
  set 25: ../bound25/bounds25.jsonl.gz, line [marks, minimum, cap, exclude, proofs]
Each system is recomputed from its marks with that set's own split_bounds.
"""
import gzip, json, os, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
A40 = HERE.parent.parent
which, index, out = sys.argv[1], int(sys.argv[2]), sys.argv[3]
os.environ['A40_RECOMPUTE'] = '1'
if which == '23':
    sys.path.insert(0, str(A40 / 'research'))
    from split_bounds import System
    n, marks, minimum, cap, proofs = json.loads((A40 / 'research' / 'bounds.json').read_text())[index]
    exclude = []
    s = System(n, tuple(marks), minimum)
elif which == '25':
    sys.path.insert(0, str(A40 / 'bound25'))
    from refine import system
    with gzip.open(A40 / 'bound25' / 'bounds25.jsonl.gz', 'rt') as f:
        for j, line in enumerate(f):
            if j == index:
                marks, minimum, cap, exclude, proofs = json.loads(line)
                break
    n = 25
    s = system(tuple(marks), minimum, exclude)
    exclude = [exclude] if exclude else []
else:
    raise SystemExit('set must be 23 or 25')

sys.path.insert(0, str(HERE))
from common import build_obj  # noqa: E402
obj = build_obj(s, cap, proofs, {'set': which, 'index': index, 'n': n, 'marks': list(marks),
                                 'minimum': minimum, 'cap': cap, 'exclude': exclude})
Path(out).write_text(json.dumps(obj, separators=(',', ':')))
