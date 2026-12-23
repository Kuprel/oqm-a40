"""Export a design for Bound27.Design: rows (reduced), coset representatives, pivots, profiles.

Usage: python3 -B gen/design_export.py <set> <name> <out.json>   (set 27 or 25)
"""
import json, os, sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
A40 = HERE.parent.parent
which, name, out = sys.argv[1], sys.argv[2], sys.argv[3]
os.environ['A40_RECOMPUTE'] = '1'
sys.path.insert(0, str(A40 / ('bound27' if which == '27' else 'bound25')))
if which == '27':
    from tree import root_design
    from designs import _reduced, orthogonal, profiles_of, MUL
    dims, rows = root_design(name)
else:
    from short_spans import design
    dims, rows = design(name)
    sys.path.append(str(A40 / 'bound27'))
    from designs import _reduced, orthogonal, profiles_of, MUL
n = sum(dims)
red = _reduced(rows)
k = len(red)
pivots = [next(i for i, a in enumerate(r) if a) for r in red]
free = [i for i in range(n) if i not in pivots]
eqs = _reduced([[MUL[r[i]][r[i]] for i in free] for r in red]) if k else []
lead = [next(i for i, a in enumerate(r) if a) for r in eqs]
basis, bpiv = [], []
for f in range(len(free)):
    if f in lead:
        continue
    v = [0] * n
    v[free[f]] = 1
    for r, p in zip(eqs, lead):
        v[free[p]] = r[f]
    assert all(orthogonal(r, v) for r in red)
    basis.append(v)
    bpiv.append(free[f])
assert len(basis) == n - 2 * k
fam = [list(r) for r in red] + basis
piv = pivots + bpiv
for a, v in enumerate(fam):
    assert v[piv[a]] == 1 and all(fam[b][piv[a]] == 0 for b in range(a + 1, len(fam)))
_, cols = profiles_of(tuple(dims), [tuple(r) for r in rows])
keys = sorted({tuple(u) for c in cols for u, v in c.items() if v})
counts = [[c.get(u, 0) for c in cols] for u in keys]
Path(out).write_text(json.dumps({'name': name, 'dims': list(dims), 'rows': [list(r) for r in red],
                                 'reps': basis, 'pivots': piv,
                                 'part': [list(dims), [list(u) for u in keys], counts]}))
print(name, 'n', n, 'k', k, 'reps', len(basis), 'types', len(cols))
