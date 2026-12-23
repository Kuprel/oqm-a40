"""Random generators of Hermitian self-dual F_4 codes: uniform, tetrad-seeded and block-planted."""
import f4


def min_new_weight(basis, v, n):
    """Minimum weight over the coset v + span(basis) (new words up to scalars)."""
    vlo, vhi = f4.to_masks(v)
    best = n + 1
    for lo, hi in f4.enum_masks(basis) if basis else [(0, 0)]:
        w = ((lo ^ vlo) | (hi ^ vhi)).bit_count()
        if w < best:
            best = w
    return best


def seeded(n, rng, target):
    """Self-orthogonal seed spanned by weight-4 words whose supports tend to overlap,
    keeping minimum weight >= 4; then a uniform random completion."""
    basis, supports = [], []
    tries = 0
    while len(basis) < target and tries < 60:
        tries += 1
        if supports and rng.random() < 0.8:
            s0 = rng.choice(supports)
            kin = rng.choice([2, 2, 2, 3, 3])
            pool = [i for i in range(n) if i not in s0]
            if len(pool) < 4 - kin:
                continue
            supp = rng.sample(s0, kin) + rng.sample(pool, 4 - kin)
        else:
            supp = rng.sample(range(n), 4)
        # vectors on supp orthogonal to the seed, full weight
        rows = [[f4.CONJ[b[i]] for i in supp] for b in basis]
        ns = f4.nullspace(rows, 4) if rows else [tuple(int(i == j) for i in range(4)) for j in range(4)]
        cands = [(0, 0, 0, 0)]
        for b in ns:
            cands = [f4.add(c, f4.smul(a, b)) for c in cands for a in range(4)]
        cands = [c for c in cands if all(c)]
        if not cands:
            continue
        c = rng.choice(cands)
        v = [0] * n
        for i, a in zip(supp, c):
            v[i] = a
        v = tuple(v)
        if f4.in_span(basis, v, n):
            continue
        if min_new_weight(basis, v, n) < 4:
            continue
        basis.append(v)
        supports.append(supp)
    return f4.random_self_dual(n, rng, basis)


def block_rows(kind):
    if kind[0] == 'd':
        size = int(kind[1:])
        rows = []
        for i in range(size // 2 - 1):
            r = [0] * size
            r[2 * i] = r[2 * i + 1] = r[2 * i + 2] = r[2 * i + 3] = 1
            rows.append(tuple(r))
        return size, rows
    if kind == 'e5':
        return 5, [(1, 1, 1, 1, 0), (0, 1, 2, 3, 1)]
    if kind == 'e7':
        return 7, [(0, 0, 0, 1, 1, 1, 1), (0, 1, 1, 0, 0, 1, 1), (1, 0, 1, 0, 1, 0, 1)]
    raise ValueError(kind)


def planted(n, rng, kinds):
    """Plant the given blocks on disjoint random sites with random monomial scalings,
    then complete uniformly at random."""
    sites = list(range(n))
    rng.shuffle(sites)
    scale = [rng.randrange(1, 4) for _ in range(n)]
    basis = []
    pos = 0
    for kind in kinds:
        size, rows = block_rows(kind)
        where = sites[pos:pos + size]
        pos += size
        for r in rows:
            v = [0] * n
            for i, a in zip(where, r):
                v[i] = f4.MUL[a][scale[i]]
            basis.append(tuple(v))
    assert pos <= n
    return f4.random_self_dual(n, rng, basis)


def random_kinds(n, rng, leave=0):
    """Random multiset of listed blocks fitting in n - leave sites."""
    room = n - leave
    kinds = []
    while True:
        opts = [k for k in ('d4', 'd4', 'd6', 'd6', 'd8', 'd10', 'd12', 'e5', 'e5', 'e7', 'e7')
                if block_rows(k)[0] <= room]
        if not opts or rng.random() < 0.2:
            break
        k = rng.choice(opts)
        kinds.append(k)
        room -= block_rows(k)[0]
    return kinds
