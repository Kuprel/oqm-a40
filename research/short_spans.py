"""Local Hermitian subcodes needed when a weight-six word meets a tetrad."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product

# 0, 1, omega, omega^2, with addition by xor.
MUL = ((0,0,0,0), (0,1,2,3), (0,2,3,1), (0,3,1,2))


def orthogonal(x, y):
    s = 0
    for a,b in zip(x,y):
        s ^= MUL[MUL[a][a]][b]
    return s == 0


def plus(x,y):
    return tuple(a ^ b for a,b in zip(x,y))


def design(name):
    """Physical group sizes and a generating matrix. The first site is the root."""
    if name == 'p10':
        return (1,1,8), [(1,1,1,1,1,1,0,0,0,0), (1,1,0,0,0,0,1,1,1,1)]
    if name not in ('c4_2','c4_3','c44_22','c44_23','c6_2','c6_3','c6_4'):
        raise ValueError(name)
    blocks, hits = (tuple(map(int,t)) for t in name[1:].split('_'))
    reps = {(4,2):(1,1,0,0), (4,3):(1,2,3,0),
            (6,2):(1,1,0,0,0,0), (6,3):(0,1,0,1,0,1),
            (6,4):(2,3,0,1,0,1)}
    dims = (1,)+blocks+(5-sum(hits),)
    x = (1,)+sum((reps[k,b] for k,b in zip(blocks,hits)),())+(1,)*dims[-1]
    rows = [x]
    start = 1
    for k in blocks:
        for j in range(2,k,2):
            w = [0]*sum(dims)
            w[start] = w[start+1] = w[start+j] = w[start+j+1] = 1
            rows.append(tuple(w))
        start += k
    return dims,rows


@lru_cache(None)
def profiles(name):
    dims,rows = design(name)
    n = sum(dims)
    if not all(len(r)==n and all(orthogonal(r,s) for s in rows) for r in rows):
        raise ArithmeticError('invalid subcode')
    span = [(0,)*n]
    for r in rows:
        span = [plus(t, (MUL[b][u] for u in r)) for t in span for b in range(4)]
    # A coset has exactly one representative vanishing at the pivot sites.
    pivots = next(p for p in combinations(range(n),len(rows))
                  if len({tuple(x[i] for i in p) for x in span})==len(span))
    cuts = [sum(dims[:i]) for i in range(len(dims)+1)]
    groups = list(zip(cuts,cuts[1:]))
    columns = {}
    total = 0
    for v in product(*((0,) if i in pivots else range(4) for i in range(n))):
        if not all(orthogonal(x,v) for x in rows):
            continue
        col = Counter()
        for t in span:
            w = plus(t,v)
            col[tuple(b-a-w[a:b].count(0) for a,b in groups)] += 1
        columns[tuple(sorted(col.items()))] = col
        total += 1
    if total != 4**(n-2*len(rows)):
        raise ArithmeticError('bad number of cosets')
    return dims,list(columns.values())
