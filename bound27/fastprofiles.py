"""Coset profiles of a design with numpy. Used by the search; the replay uses designs.profiles_of."""
from collections import Counter
import numpy as np

from designs import MUL, orthogonal
from tree import INV, reduced

MULT = np.array(MUL, dtype=np.uint8)


def profiles_of(dims, rows):
    n = sum(dims)
    k = len(rows)
    if not all(len(r) == n and all(orthogonal(r, s) for s in rows) for r in rows):
        raise ArithmeticError('invalid subcode')
    red = reduced(rows)
    if len(red) != k:
        raise ArithmeticError('dependent rows')
    pivots = [next(i for i, a in enumerate(r) if a) for r in red]
    free = [i for i in range(n) if i not in pivots]
    # Coset representatives: v zero at the pivots with sum conj(r_i) v_i = 0 for each row.
    eqs = [[MUL[r[i]][r[i]] for i in free] for r in red]
    ered = reduced(eqs) if eqs else ()
    if len(ered) != k:
        raise ArithmeticError('rows not independent on the free sites')
    epiv = [next(i for i, a in enumerate(r) if a) for r in ered]
    efree = [i for i in range(len(free)) if i not in epiv]
    basis = []
    for f in efree:
        v = [0]*n
        v[free[f]] = 1
        for r, p in zip(ered, epiv):
            v[free[p]] = r[f]      # characteristic two: minus is plus
        basis.append(v)
    if len(basis) != n-2*k:
        raise ArithmeticError('bad dual dimension')
    words = np.zeros((1, n), dtype=np.uint8)
    for r in red:
        r = np.array(r, dtype=np.uint8)
        words = np.concatenate([words ^ MULT[c][r][None, :] for c in range(4)])
    cuts = np.cumsum((0,)+tuple(dims))
    radix = [int(d)+1 for d in dims]
    place = np.cumprod([1]+radix[:-1])
    seen = {}
    reps = np.zeros((1, n), dtype=np.uint8)
    for v in basis:
        v = np.array(v, dtype=np.uint8)
        reps = np.concatenate([reps ^ MULT[c][v][None, :] for c in range(4)])
    chunk = max(1, (1 << 24)//(len(words)*n))
    for start in range(0, len(reps), chunk):
        block = reps[start:start+chunk]
        nz = (block[:, None, :] ^ words[None, :, :]) != 0
        code = np.zeros(nz.shape[:2], dtype=np.int64)
        for g in range(len(dims)):
            code += nz[:, :, cuts[g]:cuts[g+1]].sum(2, dtype=np.int64)*int(place[g])
        code.sort(axis=1)
        for row in np.unique(code, axis=0):
            key = row.tobytes()
            if key not in seen:
                seen[key] = row
    cols = []
    for row in seen.values():
        vals, counts = np.unique(row, return_counts=True)
        col = Counter()
        for val, c in zip(vals.tolist(), counts.tolist()):
            t = []
            for rdx in radix:
                t.append(val % rdx)
                val //= rdx
            col[tuple(t)] = c
        cols.append(col)
    cols.sort(key=lambda c: (min(map(sum, c)), sorted(c.items())))
    return tuple(dims), cols
