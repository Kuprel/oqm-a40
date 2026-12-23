"""Actual Hermitian self-dual codes over the field of four elements, for tests.

Not part of any proof. Call setup(sites) first. A vector is a tuple of
0, 1, 2, 3 (2 and 3 are the two primitive elements); packed, it is an integer
with two bits a site.
"""
from collections import Counter
from math import comb

import numpy as np

N = M = LOW = None
MUL = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
INV = (0, 1, 3, 2)


def setup(sites):
    global N, M, LOW
    N = sites
    M = (N-2)//2
    LOW = np.uint64((4**N-1)//3)


class Skip(Exception):
    pass


def add(x, y):
    return tuple(a ^ b for a, b in zip(x, y))


def scale(c, x):
    return tuple(MUL[c][a] for a in x)


def herm(x, y):
    s = 0
    for a, b in zip(x, y):
        s ^= MUL[MUL[a][a]][b]
    return s


def rref(rows):
    rows = [list(r) for r in rows]
    piv = []
    r = 0
    for c in range(N):
        p = next((i for i in range(r, len(rows)) if rows[i][c]), None)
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


def rank(rows):
    return len(rref(rows)[0]) if rows else 0


def dual_basis(rows):
    if not rows:
        return [tuple(int(i == j) for j in range(N)) for i in range(N)]
    red, piv = rref([tuple(MUL[a][a] for a in r) for r in rows])
    out = []
    for f in range(N):
        if f in piv:
            continue
        v = [0]*N
        v[f] = 1
        for row, p in zip(red, piv):
            v[p] = row[f]
        out.append(tuple(v))
    return out


def complete(basis, rng):
    """Extend self-orthogonal independent words to a random self-dual code."""
    basis = list(basis)
    for a in basis:
        for b in basis:
            if herm(a, b):
                raise ArithmeticError('planted words are not orthogonal')
    if rank(basis) != len(basis):
        raise ArithmeticError('planted words are dependent')
    while len(basis) < N//2:
        ns = dual_basis(basis)
        while True:
            v = (0,)*N
            for b in ns:
                v = add(v, scale(rng.randrange(4), b))
            if sum(a != 0 for a in v) % 2:
                continue
            if rank(basis+[v]) == len(basis)+1:
                break
        basis.append(v)
    return basis


def pack(v):
    return sum(a << (2*j) for j, a in enumerate(v))


def unpack(w):
    w = int(w)
    return tuple((w >> (2*j)) & 3 for j in range(N))


def enumerate_words(basis):
    words = np.zeros(1, dtype=np.uint64)
    for b in basis:
        ps = [np.uint64(pack(scale(c, b))) for c in range(4)]
        words = np.concatenate([words ^ p for p in ps])
    return words


def support_mask(sites):
    return np.uint64(sum(1 << (2*j) for j in sites))


def sites_of(mask):
    mask = int(mask)
    return tuple(j for j in range(N) if (mask >> (2*j)) & 1)


def classify_plain(basis, root):
    """classify, with every word in memory at once. Kept to check the streamed version."""
    words = enumerate_words(basis)
    nz = (words | (words >> np.uint64(1))) & LOW
    wt = np.bitwise_count(nz).astype(np.int64)
    if np.any(wt[1:] < 4):
        raise Skip('minimum weight below four')
    hit = ((nz >> np.uint64(2*root)) & np.uint64(1)).astype(bool)
    return _classified(words[wt == 4], words[wt == 6], np.bincount(wt[~hit], minlength=N+1),
                       np.bincount(wt[hit], minlength=N+1))


def blocks(order, low):
    """The words of the span in blocks of 4**low, as (block, multiplicity).

    A block is a coset of the span of the first low rows. Of three blocks that
    differ by a scalar only one is given, with multiplicity three; scalars
    change no weight on any set of sites.
    """
    inner = np.zeros(1, dtype=np.uint64)
    for b in reversed(order[:low]):         # the first rows vary fastest
        ps = [np.uint64(pack(scale(c, b))) for c in range(4)]
        inner = (np.array(ps, dtype=np.uint64)[None, :] ^ inner[:, None]).ravel()
    yield inner, 1
    outer = order[low:]
    for lead in range(len(outer)):
        shift = np.array([pack(outer[lead])], dtype=np.uint64)
        for b in outer[lead+1:]:
            ps = [np.uint64(pack(scale(c, b))) for c in range(4)]
            shift = np.concatenate([shift ^ q for q in ps])
        for h in shift:
            yield inner ^ h, 3


def classify(basis, root):
    """Tetrad components, weight-six words, and the two enumerators for the root."""
    tet, six = [], []
    a = np.zeros(N+1, dtype=np.int64)
    b = np.zeros(N+1, dtype=np.int64)
    one = np.uint64(1)
    for words, mult in blocks(list(basis), min(9, len(basis))):
        nz = (words | (words >> one)) & LOW
        wt = np.bitwise_count(nz)
        hit = ((nz >> np.uint64(2*root)) & one).astype(np.uint8)
        table = np.bincount(wt+hit*np.uint8(N+1), minlength=2*(N+1))
        if table[1:4].any() or table[N+1:N+5].any() or table[0] != (mult == 1):
            raise Skip('minimum weight below four')
        a += mult*table[:N+1]
        b += mult*table[N+1:]
        for want, out in ((4, tet), (6, six)):
            found = words[wt == want]
            out.append(found)
            if mult == 3 and len(found):
                for c in (2, 3):
                    out.append(np.array([pack(scale(c, unpack(w))) for w in found], dtype=np.uint64))
    return _classified(np.concatenate(tet), np.concatenate(six), a, b)


def _classified(tet, six, a, b):
    supports = sorted({sites_of((int(w) | (int(w) >> 1)) & int(LOW)) for w in tet})
    parent = list(range(N))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for s in supports:
        for j in s[1:]:
            parent[find(j)] = find(s[0])
    comps = {}
    for s in supports:
        comps.setdefault(find(s[0]), [set(), 0])
        comps[find(s[0])][0].update(s)
        comps[find(s[0])][1] += 1
    tets = [unpack(w) for w in tet]
    result = []
    for sites, lines in comps.values():
        size = len(sites)
        kind = None
        if size % 2 == 0 and lines == comb(size//2, 2):
            kind = 'd'+str(size)
        elif (size, lines) in ((5, 5), (7, 7)):
            kind = 'e'+str(size)
        inside = [t for t in tets if all(j in sites for j in range(N) if t[j])]
        sub = rref(inside)[0]
        if kind is None:
            if 2*len(sub) == size:
                raise Skip('self-dual factor')
            raise ArithmeticError(f'unclassified tetrad component {size} sites, {lines} lines')
        if len(sub) != {'d': size//2-1, 'e': (size-1)//2}[kind[0]]:
            raise ArithmeticError(f'{kind} with subcode of dimension {len(sub)}')
        result.append((kind, tuple(sorted(sites)), sub))
    en = ([int(a[2*j]) for j in range(M+1)], [int(b[2*j+2]) for j in range(M+1)])
    return result, [unpack(w) for w in six], en


def bernstein(a, b):
    """The numbers L_{s,k} that the certificates prove nonnegative: sign +1 then -1."""
    out = []
    for sign in (1, -1):
        p = [(-1)**j * 7**(M-j) * (3*a[j]+sign*b[j]) for j in range(M+1)]
        out += [sum(comb(M-j, k-j)*p[j] for j in range(k+1)) for k in range(M+1)]
    return out


def mix(x):
    x = x.astype(np.uint64)
    x ^= x >> np.uint64(33)
    x *= np.uint64(0xff51afd7ed558ccd)
    x ^= x >> np.uint64(33)
    x *= np.uint64(0xc4ceb9fe1a85ec53)
    x ^= x >> np.uint64(33)
    return x


def coset_profiles_plain(basis, sub, groups):
    """coset_profiles, with every word in memory at once. Kept to check the streamed version."""
    sub = rref(sub)[0] if sub else []
    order = list(sub)
    for b in basis:
        if rank(order+[b]) == len(order)+1:
            order.append(b)
    if len(order) != N//2:
        raise ArithmeticError('marked subcode is not inside the code')
    words = enumerate_words(order)
    nz = (words | (words >> np.uint64(1))) & LOW
    del words
    radix = [len(g)+1 for g in groups]
    keys = np.zeros(len(nz), dtype=np.int64)
    for g, r in zip(groups, radix):
        keys *= r
        if g:
            keys += np.bitwise_count(nz & support_mask(g)).astype(np.int64)
    del nz
    keys = keys.reshape(-1, 4**len(sub))
    with np.errstate(over='ignore'):
        h = mix(keys).sum(axis=1, dtype=np.uint64)
    _, first, counts = np.unique(h, return_index=True, return_counts=True)
    out = Counter()
    for i, c in zip(first, counts):
        col = Counter()
        for k in keys[i]:
            k = int(k)
            t = []
            for r in reversed(radix):
                t.append(k % r)
                k //= r
            col[tuple(reversed(t))] += 1
        out[frozenset(col.items())] += int(c)
    return out


def coset_profiles(basis, sub, groups):
    """Profiles of the cosets of span(sub) in the code: {frozenset of (weights, count): cosets}.

    Cosets are told apart by a 64-bit sum of mixed weight keys, and one coset
    of each kind is then read in full.
    """
    sub = rref(sub)[0] if sub else []
    order = list(sub)
    for b in basis:
        if rank(order+[b]) == len(order)+1:
            order.append(b)
    if len(order) != N//2:
        raise ArithmeticError('marked subcode is not inside the code')
    radix = [len(g)+1 for g in groups]
    size = 4**len(sub)
    one = np.uint64(1)
    total, sample = Counter(), {}
    for words, mult in blocks(order, max(len(sub), min(9, len(order)))):
        nz = (words | (words >> one)) & LOW
        keys = np.zeros(len(nz), dtype=np.int64)
        for g, r in zip(groups, radix):
            keys *= r
            if g:
                keys += np.bitwise_count(nz & support_mask(g))
        keys = keys.reshape(-1, size)
        with np.errstate(over='ignore'):
            h = mix(keys).sum(axis=1, dtype=np.uint64)
        kinds, first, counts = np.unique(h, return_index=True, return_counts=True)
        for v, i, c in zip(kinds.tolist(), first, counts.tolist()):
            total[v] += mult*c
            if v not in sample:
                sample[v] = np.unique(keys[i], return_counts=True)
    out = Counter()
    for v, c in total.items():
        col = Counter()
        for k, count in zip(*(x.tolist() for x in sample[v])):
            t = []
            for r in reversed(radix):
                t.append(k % r)
                k //= r
            col[tuple(reversed(t))] = count
        out[frozenset(col.items())] += c
    return out
