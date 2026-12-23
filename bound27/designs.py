"""Marked subcodes built from one or two short words and the tetrad blocks they meet.

A design is a list of groups of sites and generating rows. Names:

  p10            two weight-six words through the root sharing one more site
  c<blocks>_<hits>
                 a weight-six word through the root that meets the listed
                 blocks in the listed numbers of sites. Blocks are named by
                 one digit each: 4 for D4, 6 for D6, 5 for E5.
                 Example: c45_23 meets a D4 in two sites and an E5 in three.

The first site is the root. Coset profiles are found by enumeration.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product

MUL = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))

def _pairs(m):
    """D_{2m}: sites in m pairs; a word repeats a value on each pair, values summing to zero."""
    return [tuple(int(i//2 in (0, j)) for i in range(2*m)) for j in range(1, m)]


BLOCK = {
    '4': _pairs(2),
    '6': _pairs(3),
    '8': _pairs(4),
    'A': _pairs(5),
    '5': [(1, 1, 1, 1, 0), (0, 1, 2, 3, 1)],
    # E7: the binary simplex code; site c carries the bits of c = 1..7.
    '7': [tuple((c >> i) & 1 for c in range(1, 8)) for i in range(3)],
}
# Least-weight vectors of the nonzero cosets, one for each number of sites
# (at most five) in which a weight-six word through the root can meet the block.
REPS = {('4', 2): (1, 1, 0, 0), ('4', 3): (1, 2, 3, 0),
        ('6', 2): (1, 1, 0, 0, 0, 0), ('6', 3): (0, 1, 0, 1, 0, 1), ('6', 4): (2, 3, 0, 1, 0, 1),
        ('8', 2): (1, 1, 0, 0, 0, 0, 0, 0), ('8', 4): (0, 1, 0, 1, 0, 1, 0, 1),
        ('8', 5): (2, 3, 0, 1, 0, 1, 0, 1),
        ('A', 2): (1, 1, 0, 0, 0, 0, 0, 0, 0, 0), ('A', 5): (0, 1, 0, 1, 0, 1, 0, 1, 0, 1)}


def orthogonal(x, y):
    s = 0
    for a, b in zip(x, y):
        s ^= MUL[MUL[a][a]][b]
    return s == 0


def plus(x, y):
    return tuple(a ^ b for a, b in zip(x, y))


def _first(kind, weight):
    rows = BLOCK[kind]
    for v in product(range(4), repeat=len(rows[0])):
        if sum(1 for a in v if a) == weight and all(orthogonal(r, v) for r in rows):
            return v
    raise ArithmeticError('no such word')


REPS['5', 3] = _first('5', 3)
REPS['7', 3] = _first('7', 3)


def design(name):
    """Group sizes and generating rows. The first site is the root."""
    if name == 'p10':
        return (1, 1, 8), [(1, 1, 1, 1, 1, 1, 0, 0, 0, 0), (1, 1, 0, 0, 0, 0, 1, 1, 1, 1)]
    if name == 'p13':
        # Three words through the root, each two sharing the root and one more
        # site. Sites: root; the three shared sites; nine others.
        def word(sites):
            return tuple(int(i in sites) for i in range(13))
        return (1, 3, 9), [word({0, 1, 2, 4, 5, 6}), word({0, 1, 3, 7, 8, 9}),
                           word({0, 2, 3, 10, 11, 12})]
    if name[0] == 'z':
        import json
        from pathlib import Path
        import hashlib
        text = (Path(__file__).with_name('auto_designs')/(name+'.json')).read_text()
        if 'z'+hashlib.sha1(text.encode()).hexdigest()[:12] != name:
            raise ArithmeticError(f'stored design {name} does not match its name')
        dims, rows = json.loads(text)
        return tuple(dims), [tuple(r) for r in rows]
    if name[0] != 'c' or '_' not in name:
        raise ValueError(name)
    blocks, hits = name[1:].split('_')
    hits = tuple(map(int, hits))
    if len(blocks) != len(hits) or sum(hits) > 5 or any((b, h) not in REPS for b, h in zip(blocks, hits)):
        raise ValueError(name)
    sizes = tuple(len(BLOCK[b][0]) for b in blocks)
    dims = (1,)+sizes+(5-sum(hits),)
    x = (1,)+sum((REPS[b, h] for b, h in zip(blocks, hits)), ())+(1,)*dims[-1]
    rows = [x]
    start = 1
    for b, k in zip(blocks, sizes):
        for g in BLOCK[b]:
            w = [0]*sum(dims)
            w[start:start+k] = g
            rows.append(tuple(w))
        start += k
    return dims, rows


@lru_cache(None)
def profiles(name):
    """Coset profiles, kept on disk because the larger designs take minutes."""
    import json
    from pathlib import Path
    cache = Path(__file__).with_name('profile_cache')/(name+'.json')
    # The replay sets A40_RECOMPUTE so that nothing is read from the cache.
    if __import__('os').environ.get('A40_RECOMPUTE'):
        return _profiles(name)
    if cache.exists():
        dims, cols = json.loads(cache.read_text())
        return tuple(dims), [Counter({tuple(k): v for k, v in col}) for col in cols]
    dims, cols = _profiles(name)
    cache.parent.mkdir(exist_ok=True)
    tmp = cache.with_suffix('.tmp%d' % __import__('os').getpid())
    tmp.write_text(json.dumps([list(dims), [sorted(c.items()) for c in cols]]))
    tmp.replace(cache)
    return dims, cols


def _profiles(name):
    return profiles_of(*design(name))


def _reduced(rows):
    """Reduced echelon form over the field of four elements."""
    inv = (0, 1, 3, 2)
    rows = [list(r) for r in rows]
    lead = 0
    for col in range(len(rows[0]) if rows else 0):
        piv = next((i for i in range(lead, len(rows)) if rows[i][col]), None)
        if piv is None:
            continue
        rows[lead], rows[piv] = rows[piv], rows[lead]
        c = inv[rows[lead][col]]
        rows[lead] = [MUL[c][a] for a in rows[lead]]
        for i in range(len(rows)):
            if i != lead and rows[i][col]:
                c = rows[i][col]
                rows[i] = [a ^ MUL[c][b] for a, b in zip(rows[i], rows[lead])]
        lead += 1
        if lead == len(rows):
            break
    return [tuple(r) for r in rows[:lead]]


def _pack(v):
    """A vector as one integer, two bits a site, so that addition is XOR."""
    x = 0
    for i, a in enumerate(v):
        x |= a << (2*i)
    return x


def _all(vectors, n):
    """Every combination of the vectors, packed."""
    out = [0]
    for v in vectors:
        multiples = [_pack(tuple(MUL[c][a] for a in v)) for c in range(4)]
        out = [t ^ m for t in out for m in multiples]
    return out


def profiles_of(dims, rows):
    """Weight profiles of the cosets of the span of rows in its dual.

    Returns dims and one Counter per distinct coset type, the zero coset
    first: profile (weights on the groups of sites) -> number of words.
    """
    n = sum(dims)
    k = len(rows)
    if not all(len(r) == n and all(orthogonal(r, s) for s in rows) for r in rows):
        raise ArithmeticError('invalid subcode')
    red = _reduced(rows)
    if len(red) != k:
        raise ArithmeticError('dependent rows')
    pivots = [next(i for i, a in enumerate(r) if a) for r in red]
    free = [i for i in range(n) if i not in pivots]
    # A coset has exactly one representative v vanishing at the pivot sites.
    # It lies in the dual when sum conj(r_i) v_i = 0 for every row r.
    eqs = _reduced([[MUL[r[i]][r[i]] for i in free] for r in red]) if k else []
    if len(eqs) != k:
        raise ArithmeticError('rows dependent away from the pivots')
    lead = [next(i for i, a in enumerate(r) if a) for r in eqs]
    basis = []
    for f in range(len(free)):
        if f in lead:
            continue
        v = [0]*n
        v[free[f]] = 1
        for r, p in zip(eqs, lead):
            v[free[p]] = r[f]          # minus is plus in characteristic two
        if not all(orthogonal(r, v) for r in rows):
            raise ArithmeticError('bad dual vector')
        basis.append(v)
    if len(basis) != n-2*k:
        raise ArithmeticError('bad number of cosets')
    words = _all(red, n)
    reps = _all(basis, n)
    low = sum(1 << (2*i) for i in range(n))
    cuts = [sum(dims[:i]) for i in range(len(dims)+1)]
    masks = [sum(1 << (2*i) for i in range(a, b)) for a, b in zip(cuts, cuts[1:])]
    radix = [d+1 for d in dims]
    place = [1]
    for r in radix[:-1]:
        place.append(place[-1]*r)
    terms = list(zip(masks, place))
    seen = {}
    for v in reps:
        col = Counter()
        for t in words:
            x = v ^ t
            x = (x | (x >> 1)) & low
            code = 0
            for m, pl in terms:
                code += (x & m).bit_count()*pl
            col[code] += 1
        seen[tuple(sorted(col.items()))] = col
    cols = []
    for col in seen.values():
        out = Counter()
        for code, c in col.items():
            t = []
            for r in radix:
                t.append(code % r)
                code //= r
            out[tuple(t)] = c
        cols.append(out)
    # The zero coset first, as the systems expect.
    cols.sort(key=lambda c: (min(map(sum, c)), sorted(c.items())))
    return tuple(dims), cols
