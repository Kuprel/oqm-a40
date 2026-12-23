"""Tetrad components of a Hermitian self-dual (or self-orthogonal) F_4 code, with an
independent classifier.  Used by the Claim B and Claim C tests."""
from itertools import combinations
from math import comb
import f4


def tetrad_table(basis, n):
    """Return (dict support_mask -> list of (lo,hi) weight-4 words, minimum weight, weight dist)."""
    found = {}
    dist = [0] * (n + 1)
    for lo, hi in f4.enum_masks(basis):
        s = lo | hi
        w = s.bit_count()
        dist[w] += 1
        if w == 4:
            found.setdefault(s, []).append((lo, hi))
    minw = next(w for w in range(1, n + 1) if dist[w]) if any(dist[1:]) else None
    return found, minw, dist


def components(found):
    """Connected components of supports under 'supports intersect'."""
    sup = list(found)
    parent = list(range(len(sup)))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a
    for i in range(len(sup)):
        for j in range(i):
            if sup[i] & sup[j]:
                ra, rb = find(i), find(j)
                if ra != rb:
                    parent[ra] = rb
    groups = {}
    for i, s in enumerate(sup):
        groups.setdefault(find(i), []).append(s)
    return list(groups.values())


def bits(mask):
    out = []
    i = 0
    while mask:
        if mask & 1:
            out.append(i)
        mask >>= 1
        i += 1
    return out


def scaling(sups, found, n):
    """Try to find a diagonal scaling making every tetrad word constant on its support.
    Returns dict site -> scale, or None when inconsistent."""
    words = [f4.from_masks(*found[s][0], n) for s in sups]
    scale = {}
    sites = sorted(set(i for s in sups for i in bits(s)))
    scale[sites[0]] = 1
    changed = True
    while changed:
        changed = False
        for w in words:
            supp = [i for i in range(n) if w[i]]
            known = [i for i in supp if i in scale]
            if not known:
                continue
            c = f4.MUL[w[known[0]]][scale[known[0]]]          # the constant value of w_i s_i
            for i in supp:
                need = f4.MUL[c][f4.INV[w[i]]]
                if i in scale:
                    if scale[i] != need:
                        return None
                else:
                    scale[i] = need
                    changed = True
    return scale if len(scale) == len(sites) else None


def classify(sups, found, n):
    """Return (type string, info).  Types: 'D2k', 'E5', 'E7', 'SD6', 'SD8', 'OTHER'."""
    site_mask = 0
    for s in sups:
        site_mask |= s
    sites = bits(site_mask)
    ns = len(sites)
    tau = len(sups)
    words = [f4.from_masks(*found[s][0], n) for s in sups]
    r = f4.rank(words, n)
    info = dict(sites=ns, tetrads=tau, dim=r, site_mask=site_mask)
    # pairwise intersection sizes
    inter = sorted(set((a & b).bit_count() for a, b in combinations(sups, 2)))
    info['inter'] = inter
    # D_{2k}
    if ns % 2 == 0:
        k = ns // 2
        if tau == comb(k, 2) and r == k - 1:
            ok = True
            if k >= 3:
                partner = {}
                for i in sites:
                    common = site_mask
                    for s in sups:
                        if s >> i & 1:
                            common &= s
                    b = bits(common)
                    if len(b) != 2:
                        ok = False
                        break
                    partner[i] = b[0] if b[1] == i else b[1]
                if ok:
                    ok = all(partner[partner[i]] == i for i in sites)
                if ok:
                    pairs = sorted(set(tuple(sorted((i, partner[i]))) for i in sites))
                    want = set((1 << a | 1 << b | 1 << c | 1 << d)
                               for (a, b), (c, d) in combinations(pairs, 2))
                    ok = len(pairs) == k and want == set(sups)
            if ok and scaling(sups, found, n) is not None:
                return 'D%d' % ns, info
    if ns == 5 and tau == 5 and r == 2:
        # all 15 nonzero words of the span have weight 4 (MDS [5,2,4]); ratios all distinct
        basis, _ = f4.rref(words, n)
        d = f4.weight_dist(basis, n)
        if d[0] == 1 and d[4] == 15 and sum(d) == 16 and inter == [3] and scaling(sups, found, n) is None:
            return 'E5', info
    if ns == 7 and tau == 7 and r == 3:
        basis, _ = f4.rref(words, n)
        d = f4.weight_dist(basis, n)
        if d[0] == 1 and d[4] == 21 and d[6] == 42 and inter == [2] and scaling(sups, found, n) is not None:
            return 'E7', info
    if ns in (6, 8) and r == ns // 2:
        return 'SD%d' % ns, info
    return 'OTHER', info


def analyse(basis, n):
    found, minw, dist = tetrad_table(basis, n)
    comps = components(found)
    out = []
    for sups in comps:
        t, info = classify(sups, found, n)
        info['sups'] = sups
        out.append((t, info))
    return found, minw, dist, out


def shortened_dim(basis, n, S_mask):
    """Dimension of the subcode supported inside the site set S."""
    cols = [i for i in range(n) if not (S_mask >> i & 1)]
    rest = [[b[i] for i in cols] for b in basis]
    return len(basis) - f4.rank(rest, len(cols))


def self_dual_factors(basis, n, sizes=(6, 8)):
    """All site subsets S of the given sizes carrying a self-dual subcode (brute force)."""
    out = []
    for size in sizes:
        if size > n:
            continue
        for S in combinations(range(n), size):
            m = 0
            for i in S:
                m |= 1 << i
            if shortened_dim(basis, n, m) == size // 2:
                out.append(m)
    return out
