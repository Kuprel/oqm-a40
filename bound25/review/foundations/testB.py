"""Claim B: tetrad components of random Hermitian self-dual F_4 codes.

usage: testB.py <seed> <spec> ...   with spec = N:mode:count, mode in u (uniform), s (seeded), p (planted)
"""
import sys, random, time
from collections import Counter
from fractions import Fraction
import f4, comp, gen


def polymul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def root_polys(basis, n):
    """A(y), B(y) in y = -t^2 for root = coordinate 0."""
    m = n // 2
    A = [0] * (m + 1)
    B = [0] * (m + 1)
    for lo, hi in f4.enum_masks(basis):
        s = lo | hi
        w = s.bit_count()
        if s & 1:
            B[(w - 2) // 2] += 1
        else:
            A[w // 2] += 1
    return A, B


def subcode_on(basis, n, mask):
    """Basis of the subcode supported inside mask."""
    cols = [i for i in range(n) if not (mask >> i & 1)]
    # combinations c of basis rows with sum_r c_r b_r[i] = 0 for i in cols
    if not cols:
        return list(basis)
    eqs = [[b[i] for b in basis] for i in cols]
    ns = f4.nullspace(eqs, len(basis))
    out = []
    for c in ns:
        v = (0,) * n
        for a, b in zip(c, basis):
            if a:
                v = f4.add(v, f4.smul(a, b))
        out.append(v)
    return out


def check_factor(basis, n, mask, stats):
    """Claim B(i) for a self-dual subcode on the site set mask not containing the root 0."""
    E = subcode_on(basis, n, mask)
    full = (1 << n) - 1
    Dp = subcode_on(basis, n, full & ~mask)
    size = mask.bit_count()
    assert len(E) == size // 2, 'not a self-dual factor'
    ok = len(Dp) == n // 2 - size // 2 and f4.rank(E + Dp, n) == n // 2
    # projection of every basis word on the sites is in E
    for b in basis:
        proj = tuple(a if mask >> i & 1 else 0 for i, a in enumerate(b))
        ok = ok and f4.in_span(E, proj, n)
    W = [0] * (size // 2 + 1)
    for lo, hi in f4.enum_masks(E):
        W[(lo | hi).bit_count() // 2] += 1
    A, B = root_polys(basis, n)
    A2, B2 = root_polys(Dp, n)
    ok = ok and trim(polymul(W, A2)) == trim(A) and trim(polymul(W, B2)) == trim(B)
    # positivity of W(-t^2) for 0 <= t^2 <= 1/3 on an exact grid
    pos = all(sum(c * Fraction(-k, 300) ** j for j, c in enumerate(W)) > 0 for k in range(0, 100))
    at_third = sum(c * Fraction(-1, 3) ** j for j, c in enumerate(W))
    stats['factor_checks'] += 1
    stats['factor_fail'] += (not ok)
    stats['factor_nonpos'] += (not pos)
    stats['factor_neg_at_pure'] += (at_third < 0)


def main():
    seed = int(sys.argv[1])
    rng = random.Random(seed)
    total = Counter()
    types = Counter()
    by_len = {}
    stats = Counter()
    exceptions = []
    t0 = time.time()
    for spec in sys.argv[2:]:
        N, mode, count = spec.split(':')
        N, count = int(N), int(count)
        made = kept = 0
        while kept < count and made < 40 * count:
            made += 1
            if mode == 'u':
                basis = f4.random_self_dual(N, rng)
            elif mode == 's':
                basis = gen.seeded(N, rng, rng.randrange(1, N // 2 + 1))
            else:
                basis = gen.planted(N, rng, gen.random_kinds(N, rng, leave=rng.choice([0, 0, 1, 2, 3, 4])))
            found, minw, dist, comps = comp.analyse(basis, N)
            assert all(dist[w] == 0 for w in range(1, N + 1, 2)), 'odd weight in a self-dual code'
            if minw == 2:
                stats['weight2_discarded', N] += 1
                # Claim B(i) on a weight-two pair away from the root, for a subsample
                if stats['pair_checks'] < 400:
                    for lo, hi in f4.enum_masks(basis):
                        s = lo | hi
                        if s.bit_count() == 2 and not s & 1:
                            stats['pair_checks'] += 1
                            check_factor(basis, N, s, stats)
                            break
                continue
            kept += 1
            total[N, mode] += 1
            # two distinct tetrads never share a support; supports never meet in one site
            assert all(len(v) == 3 for v in found.values()), 'two tetrads with one support'
            sig = []
            has_exc = False
            for t, info in comps:
                types[t] += 1
                by_len.setdefault(N, Counter())[t] += 1
                sig.append(t)
                if 1 in info['inter']:
                    exceptions.append(('intersection of size one', N, basis))
                if t in ('SD6', 'SD8'):
                    has_exc = True
                    # the component should be the hexacode (15 tetrads) or E_8 (14 tetrads)
                    stats[t, info['tetrads']] += 1
                    if not (info['site_mask'] & 1):
                        check_factor(basis, N, info['site_mask'], stats)
                if t == 'OTHER':
                    exceptions.append(('unlisted component', N, basis, {k: v for k, v in info.items() if k != 'sups'}))
            stats['sig', N, tuple(sorted(sig))] += 1
            # brute-force search for self-dual subcodes on 6 or 8 sites, on a subsample
            limit = {8: 10 ** 9, 10: 10 ** 9, 12: 150, 14: 40, 16: 12}.get(N, 0)
            if stats['brute', N] < limit:
                stats['brute', N] += 1
                fac = comp.self_dual_factors(basis, N)
                comp_masks = sorted(info['site_mask'] for t, info in comps if t in ('SD6', 'SD8'))
                if sorted(fac) != comp_masks:
                    exceptions.append(('factor/component mismatch', N, basis, fac, comp_masks))
                if not fac and any(t not in ('E5', 'E7') and not t.startswith('D') for t, _ in comps):
                    exceptions.append(('unlisted without factor', N, basis))
        print(f'{spec}: generated {made}, kept {kept} (min weight >= 4), t={time.time()-t0:.0f}s', flush=True)
    print('\ncodes kept by (N, mode):', dict(sorted(total.items())))
    print('component counts by type:', dict(sorted(types.items())))
    for N in sorted(by_len):
        print(f'  N={N}:', dict(sorted(by_len[N].items())))
    print('exceptional self-dual components (type, tetrads): ',
          {k: v for k, v in stats.items() if k[0] in ('SD6', 'SD8')})
    print('brute-force 6/8-site factor searches:', {k[1]: v for k, v in stats.items() if k[0] == 'brute'})
    print('weight-2 discards:', {k[1]: v for k, v in stats.items() if k[0] == 'weight2_discarded'})
    print('factor (B(i)) checks:', stats['factor_checks'], 'of which weight-2 pairs:', stats['pair_checks'],
          'failures:', stats['factor_fail'], 'nonpositive W on grid:', stats['factor_nonpos'],
          'negative at t^2=1/3:', stats['factor_neg_at_pure'])
    sigs = Counter()
    for k, v in stats.items():
        if k[0] == 'sig':
            sigs[k[1], k[2]] += v
    print('distinct (N, component multiset) signatures:', len(sigs))
    for (N, s), v in sorted(sigs.items(), key=lambda kv: (kv[0][0], -kv[1]))[:400]:
        print(f'   N={N} x{v}: {" ".join(s) if s else "(no tetrads)"}')
    print('EXCEPTIONS:', len(exceptions))
    for e in exceptions[:10]:
        print('  ', e)


if __name__ == '__main__':
    main()
