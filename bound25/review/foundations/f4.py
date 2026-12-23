"""Independent F_4 arithmetic for the referee tests.

Elements 0,1,2,3 = 0, 1, w, w^2 (w^2 = w+1).  Addition is XOR.
Hermitian form <u,v> = sum conj(u_i) v_i with conj(a) = a^2.
"""
import random

MUL = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
CONJ = [0, 1, 3, 2]
INV = [None, 1, 3, 2]

# self-test of the field table
for _a in range(4):
    assert CONJ[_a] == MUL[_a][_a]
    for _b in range(4):
        assert MUL[_a][_b] == MUL[_b][_a]
        for _c in range(4):
            assert MUL[_a][MUL[_b][_c]] == MUL[MUL[_a][_b]][_c]
            assert MUL[_a][_b ^ _c] == MUL[_a][_b] ^ MUL[_a][_c]
assert MUL[2][2] == 3 and MUL[2][3] == 1 and (2 ^ 1) == 3
for _a in range(1, 4):
    assert MUL[_a][INV[_a]] == 1


def herm(u, v):
    s = 0
    for a, b in zip(u, v):
        s ^= MUL[CONJ[a]][b]
    return s


def wt(u):
    return sum(1 for a in u if a)


def add(u, v):
    return tuple(a ^ b for a, b in zip(u, v))


def smul(c, u):
    return tuple(MUL[c][a] for a in u)


def rref(rows, ncols):
    rows = [list(r) for r in rows]
    piv = []
    r = 0
    for c in range(ncols):
        if r == len(rows):
            break
        p = None
        for i in range(r, len(rows)):
            if rows[i][c]:
                p = i
                break
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        inv = INV[rows[r][c]]
        rows[r] = [MUL[inv][a] for a in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                f = rows[i][c]
                rows[i] = [a ^ MUL[f][b] for a, b in zip(rows[i], rows[r])]
        piv.append(c)
        r += 1
    return [tuple(x) for x in rows[:r]], piv


def rank(rows, ncols):
    return len(rref(rows, ncols)[0]) if rows else 0


def nullspace(rows, ncols):
    """Basis of {v : sum_c rows[i][c] v[c] = 0 for all i}."""
    R, piv = rref(rows, ncols)
    free = [c for c in range(ncols) if c not in piv]
    basis = []
    for f in free:
        v = [0] * ncols
        v[f] = 1
        for i, p in enumerate(piv):
            v[p] = R[i][f]
        basis.append(tuple(v))
    return basis


def hdual(basis, n):
    """Hermitian dual: v with sum conj(c_i) v_i = 0 for every c in the span."""
    if not basis:
        return [tuple(1 if i == j else 0 for i in range(n)) for j in range(n)]
    return nullspace([[CONJ[a] for a in b] for b in basis], n)


def rand_comb(basis, rng):
    v = (0,) * len(basis[0])
    for b in basis:
        c = rng.randrange(4)
        if c:
            v = add(v, smul(c, b))
    return v


def in_span(basis, v, n):
    if not basis:
        return not any(v)
    return rank(list(basis) + [v], n) == rank(list(basis), n)


def to_masks(v):
    lo = hi = 0
    for i, a in enumerate(v):
        if a & 1:
            lo |= 1 << i
        if a & 2:
            hi |= 1 << i
    return lo, hi


def from_masks(lo, hi, n):
    return tuple(((lo >> i) & 1) | (((hi >> i) & 1) << 1) for i in range(n))


def enum_masks(basis):
    """All words of the F_4 span as (lo, hi) bit masks, Gray-code order."""
    gens = []
    for b in basis:
        lo, hi = to_masks(b)
        gens.append((lo, hi))
        gens.append((hi, lo ^ hi))      # w * b
    lo = hi = 0
    yield lo, hi
    for i in range(1, 1 << len(gens)):
        j = (i & -i).bit_length() - 1
        glo, ghi = gens[j]
        lo ^= glo
        hi ^= ghi
        yield lo, hi


# check w*b in mask form against the table
for _a in range(4):
    _lo, _hi = _a & 1, (_a >> 1) & 1
    assert MUL[2][_a] == (_hi | ((_lo ^ _hi) << 1))


def weight_dist(basis, n):
    d = [0] * (n + 1)
    for lo, hi in enum_masks(basis):
        d[(lo | hi).bit_count()] += 1
    return d


def is_self_orthogonal(basis):
    return all(herm(a, b) == 0 for a in basis for b in basis)


def random_self_dual(n, rng, seed_basis=()):
    """Extend seed_basis (self-orthogonal) to a self-dual code by repeatedly
    adjoining a random isotropic vector of the dual."""
    basis = list(seed_basis)
    assert is_self_orthogonal(basis)
    while len(basis) < n // 2:
        dual = hdual(basis, n)
        while True:
            v = rand_comb(dual, rng)
            if wt(v) % 2 == 0 and any(v) and not in_span(basis, v, n):
                break
        basis.append(v)
    assert is_self_orthogonal(basis) and rank(basis, n) == n // 2
    return basis


def kraw(q, n, j, w):
    """[z^j] (1-z)^w (1+(q-1)z)^(n-w), by polynomial multiplication."""
    poly = [1]
    for a in range(n):
        b = -1 if a < w else q - 1
        new = [0] * (len(poly) + 1)
        for i, c in enumerate(poly):
            new[i] += c
            new[i + 1] += b * c
        poly = new
    return poly[j] if j < len(poly) else 0
