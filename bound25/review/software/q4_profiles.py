"""Independent brute-force coset profiles. F4 as GF(2)[w]/(w^2+w+1): element = a + b*w -> integer a + 2b.
Own multiplication (via log table), own Hermitian form, own generator matrices typed from the README prose."""
import sys, itertools
from collections import Counter
import numpy as np
from split_bounds import local

# multiplication: 1 = w^0, 2 = w, 3 = w^2 = w+1
LOG = {1:0, 2:1, 3:2}; EXP = [1,2,3]
def mul(a,b):
    if a == 0 or b == 0: return 0
    return EXP[(LOG[a]+LOG[b]) % 3]
assert mul(2,2) == 3 and mul(2,3) == 1 and mul(3,3) == 2 and (2 ^ 1) == 3
MULT = np.array([[mul(a,b) for b in range(4)] for a in range(4)], dtype=np.uint8)
CONJ = np.array([mul(a,a) for a in range(4)], dtype=np.uint8)   # a^2 = conjugate

def all_vectors(n):
    idx = np.arange(4**n, dtype=np.int64)
    return np.stack([(idx >> (2*i)) & 3 for i in range(n)], axis=1).astype(np.uint8)

def herm(row, V):
    # sum_i row_i^2 * v_i
    s = np.zeros(len(V), dtype=np.uint8)
    for i, r in enumerate(row):
        s ^= MULT[CONJ[r]][V[:, i]]
    return s

def span(rows, n):
    S = np.zeros((1, n), dtype=np.uint8)
    for r in rows:
        r = np.array(r, dtype=np.uint8)
        S = np.concatenate([S ^ MULT[c][r][None, :] for c in range(4)], axis=0)
    return S

def coset_profiles(rows, groups):
    """groups: list of lists of site indices. Returns Counter{profile(frozen) : number of cosets}"""
    n = len(rows[0])
    for r in rows:
        assert len(r) == n
    # self-orthogonal?
    R = np.array(rows, dtype=np.uint8)
    for r in rows:
        assert not herm(r, R).any(), 'rows not self-orthogonal'
    V = all_vectors(n)
    ok = np.ones(len(V), dtype=bool)
    for r in rows:
        ok &= herm(r, V) == 0
    P = V[ok]
    U = span(rows, n)
    assert len({tuple(u) for u in U}) == 4**len(rows), 'rows dependent'
    assert len(P) == 4**(n-len(rows))
    code = lambda A: (A.astype(np.int64) << (2*np.arange(n))).sum(axis=1)
    # canonical representative: minimum code over the coset
    canon = None
    for u in U:
        c = code(P ^ u[None, :])
        canon = c if canon is None else np.minimum(canon, c)
    W = np.stack([(P[:, g] != 0).sum(axis=1) for g in groups], axis=1)
    order = np.argsort(canon, kind='stable')
    canon_s = canon[order]; W_s = W[order]
    bounds = np.flatnonzero(np.diff(canon_s)) + 1
    starts = np.concatenate([[0], bounds]); ends = np.concatenate([bounds, [len(canon_s)]])
    out = Counter()
    for a, b in zip(starts, ends):
        assert b - a == len(U)
        prof = Counter(map(tuple, W_s[a:b].tolist()))
        out[tuple(sorted(prof.items()))] += 1
    assert sum(out.values()) == 4**(n-2*len(rows))
    return out

def key(c):
    return tuple(sorted((tuple(k), v) for k, v in c.items() if v))

def compare(label, rows, groups, shape, cols, expect_shape):
    mine = coset_profiles(rows, groups)
    theirs = [key(c) for c in cols]
    ok = set(mine) == set(theirs) and tuple(shape) == tuple(expect_shape)
    dup = len(theirs) - len(set(theirs))
    zero_first = min(sum(k) for k, _ in theirs[0]) == 0
    nzero = sum(1 for t in theirs if min(sum(k) for k, _ in t) == 0)
    print(f'{label:28s} match={ok} types={len(mine)} cosets={sum(mine.values())} dups_in_code={dup} index0_is_zero_coset={zero_first} zero_types={nzero}')
    if not ok:
        print('   only mine:', sorted(set(mine)-set(theirs))[:3]); print('   only code:', sorted(set(theirs)-set(mine))[:3])
    return ok

w, w2 = 2, 3
allok = True
# ---- c44_23: root, D4 block A (x meets in 2: (1,1,0,0)), D4 block B (x meets in 3: (1,w,w^2,0)), no extra singleton
rows = [(1, 1,1,0,0, 1,w,w2,0), (0, 1,1,1,1, 0,0,0,0), (0, 0,0,0,0, 1,1,1,1)]
sh, cols = local('c44_23', 1)
allok &= compare('c44_23', rows, [[0],[1,2,3,4],[5,6,7,8],[]], sh, cols, (1,4,4,0))
# ---- c44_22
rows = [(1, 1,1,0,0, 1,1,0,0, 1), (0, 1,1,1,1, 0,0,0,0, 0), (0, 0,0,0,0, 1,1,1,1, 0)]
sh, cols = local('c44_22', 1)
allok &= compare('c44_22', rows, [[0],[1,2,3,4],[5,6,7,8],[9]], sh, cols, (1,4,4,1))
# ---- c4_2, c4_3
rows = [(1, 1,1,0,0, 1,1,1), (0, 1,1,1,1, 0,0,0)]
sh, cols = local('c4_2', 1)
allok &= compare('c4_2', rows, [[0],[1,2,3,4],[5,6,7]], sh, cols, (1,4,3))
rows = [(1, 1,w,w2,0, 1,1), (0, 1,1,1,1, 0,0)]
sh, cols = local('c4_3', 1)
allok &= compare('c4_3', rows, [[0],[1,2,3,4],[5,6]], sh, cols, (1,4,2))
# ---- c6_2, c6_3, c6_4 ; D6 = {(a,a,b,b,c,c): a+b+c=0}
d6a, d6b = (1,1,1,1,0,0), (0,0,1,1,1,1)
rows = [(1, 1,1,0,0,0,0, 1,1,1), (0,)+d6a+(0,0,0), (0,)+d6b+(0,0,0)]
sh, cols = local('c6_2', 1)
allok &= compare('c6_2', rows, [[0],[1,2,3,4,5,6],[7,8,9]], sh, cols, (1,6,3))
rows = [(1, 0,1,0,1,0,1, 1,1), (0,)+d6a+(0,0), (0,)+d6b+(0,0)]
sh, cols = local('c6_3', 1)
allok &= compare('c6_3', rows, [[0],[1,2,3,4,5,6],[7,8]], sh, cols, (1,6,2))
rows = [(1, w,w2,0,1,0,1, 1), (0,)+d6a+(0,), (0,)+d6b+(0,)]
sh, cols = local('c6_4', 1)
allok &= compare('c6_4', rows, [[0],[1,2,3,4,5,6],[7]], sh, cols, (1,6,1))
# ---- p10: root, shared site s, 8 others
rows = [(1,1, 1,1,1,1, 0,0,0,0), (1,1, 0,0,0,0, 1,1,1,1)]
sh, cols = local('p10', 1)
allok &= compare('p10', rows, [[0],[1],list(range(2,10))], sh, cols, (1,1,8))
# ---- marked w6, root at every position; and unmarked
for pos in range(6):
    sh, cols = local('w6', 1)
    allok &= compare(f'w6 marked (root at site {pos})', [(1,)*6], [[pos],[i for i in range(6) if i != pos]], sh, cols, (1,5))
sh, cols = local('w6', 0)
allok &= compare('w6 unmarked', [(1,)*6], [list(range(6))], sh, cols, (6,))
# ---- r12 (three D4 blocks, unmarked, one weight group), r8
rows = [(1,1,1,1)+(0,)*8, (0,)*4+(1,1,1,1)+(0,)*4, (0,)*8+(1,1,1,1)]
sh, cols = local('r12', 0)
allok &= compare('r12', rows, [list(range(12))], sh, cols, (12,))
rows = [(1,1,1,1)+(0,)*4, (0,)*4+(1,1,1,1)]
sh, cols = local('r8', 0)
allok &= compare('r8', rows, [list(range(8))], sh, cols, (8,))
# ---- u12 (two D6), v10 (two E5)
rows = [d6a+(0,)*6, d6b+(0,)*6, (0,)*6+d6a, (0,)*6+d6b]
sh, cols = local('u12', 0)
allok &= compare('u12', rows, [list(range(12))], sh, cols, (12,))
e5a, e5b = (1,1,1,1,0), (0,1,w,w2,1)
rows = [e5a+(0,)*5, e5b+(0,)*5, (0,)*5+e5a, (0,)*5+e5b]
sh, cols = local('v10', 0)
allok &= compare('v10', rows, [list(range(10))], sh, cols, (10,))
# ---- D8, D10 marked at every site and unmarked (brute force, not the Fourier method)
for k in (2, 3, 4, 5):
    n = 2*k
    rows = []
    for j in range(1, k):
        r = [0]*n; r[0] = r[1] = r[2*j] = r[2*j+1] = 1; rows.append(tuple(r))
    sh, cols = local(f'd{n}', 0)
    allok &= compare(f'd{n} unmarked', rows, [list(range(n))], sh, cols, (n,))
    for pos in (range(n) if n <= 8 else (0, 1, 5, n-1)):
        sh, cols = local(f'd{n}', 1)
        allok &= compare(f'd{n} marked (site {pos})', rows, [[pos],[i for i in range(n) if i != pos]], sh, cols, (1,n-1))
# ---- E5, E7 marked at every site
E7 = [tuple((x >> j) & 1 for x in range(1, 8)) for j in range(3)]
for name, rows in (('e5', [e5a, e5b]), ('e7', E7)):
    n = len(rows[0])
    sh, cols = local(name, 0)
    allok &= compare(f'{name} unmarked', rows, [list(range(n))], sh, cols, (n,))
    for pos in range(n):
        sh, cols = local(name, 1)
        allok &= compare(f'{name} marked (site {pos})', rows, [[pos],[i for i in range(n) if i != pos]], sh, cols, (1,n-1))
print('ALL OK' if allok else 'MISMATCH FOUND')
