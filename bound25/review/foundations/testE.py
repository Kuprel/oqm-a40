"""Claim E: the Bernstein-coefficient condition of Section 2, on real codes.

For each code (root = coordinate 0): A_j, B_j, p_j = (-1)^j 7^{m-j}(3A_j + sB_j),
L_{s,k} = sum_{j<=k} C(m-j,k-j) p_j.  Checks, all in exact arithmetic:
 (a) sum_k L_{s,k} x^k (1-x)^{m-k} == sum_j p_j x^j as polynomials;
 (b) sum_j p_j (7t^2)^j == 7^m (3A(t) + sB(t)) at rational t^2;
 (c) sign of every L_{s,k}, split by whether the code satisfies the hypotheses of Sections 3-4;
 (d) 3A(t) +- B(t) >= 0 on a grid of 0 <= 7t^2 <= 1 for every code, reduced or not.

usage: testE.py <seed> <spec> ...   spec = N:mode:count
"""
import sys, random, time
from collections import Counter
from fractions import Fraction
from math import comb
import f4, comp, gen


def polymul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def bernstein_expand(L, m):
    """Coefficients of sum_k L_k x^k (1-x)^(m-k)."""
    out = [0] * (m + 1)
    for k, c in enumerate(L):
        term = [0] * k + [1]
        for _ in range(m - k):
            term = polymul(term, [1, -1])
        for i, v in enumerate(term):
            out[i] += c * v
    return out


def AB(basis, N):
    m = (N - 2) // 2
    A = [0] * (m + 1)
    B = [0] * (m + 1)
    for lo, hi in f4.enum_masks(basis):
        s = lo | hi
        w = s.bit_count()
        if s & 1:
            B[(w - 2) // 2] += 1
        else:
            A[w // 2] += 1
    return A, B, m


def analyse(basis, N, stats, bad, tag):
    A, B, m = AB(basis, N)
    assert sum(A) == 4 ** m and sum(B) == 3 * 4 ** m
    Ls = {}
    for s in (1, -1):
        p = [(-1) ** j * 7 ** (m - j) * (3 * A[j] + s * B[j]) for j in range(m + 1)]
        L = [sum(comb(m - j, k - j) * p[j] for j in range(k + 1)) for k in range(m + 1)]
        Ls[s] = L
        stats['identity_checks'] += 1
        if bernstein_expand(L, m) != p:
            stats['identity_a_fail'] += 1
        for t2 in (Fraction(0), Fraction(1, 7), Fraction(1, 20), Fraction(3, 50), Fraction(1, 3), Fraction(5, 7)):
            At = sum(a * (-t2) ** j for j, a in enumerate(A))
            Bt = sum(b * (-t2) ** j for j, b in enumerate(B))
            if sum(c * (7 * t2) ** j for j, c in enumerate(p)) != 7 ** m * (3 * At + s * Bt):
                stats['identity_b_fail'] += 1
        # value at x = 1 is L_m, at x = 0 is L_0
        assert L[m] == sum(p) and L[0] == p[0]
        neg = [k for k in range(m + 1) if L[k] < 0]
        stats[tag, 'L_total'] += m + 1
        stats[tag, 'L_negative'] += len(neg)
        stats[tag, 'L_zero'] += sum(1 for k in range(m + 1) if L[k] == 0)
        if neg:
            bad.append((tag, N, s, neg, [L[k] for k in neg], A, B, basis))
        # (d) the bound itself on a grid of x = 7 t^2
        for i in range(0, 41):
            x = Fraction(i, 40)
            val = sum(c * x ** j for j, c in enumerate(p))
            if val < 0:
                stats[tag, 'BOUND_VIOLATED'] += 1
                bad.append(('BOUND VIOLATED', tag, N, s, x, A, B, basis))
                break
    return A, B, Ls


def main():
    seed = int(sys.argv[1])
    rng = random.Random(seed)
    stats = Counter()
    bad = []
    t0 = time.time()
    # the five-qubit code via the hexacode with its root
    hexa = [(1, 0, 0, 1, 2, 2), (0, 1, 0, 2, 1, 2), (0, 0, 1, 2, 2, 1)]
    assert f4.is_self_orthogonal(hexa)
    A, B, Ls = analyse(hexa, 6, stats, bad, 'reduced')
    print('five-qubit: A =', A, 'B =', B, 'L+ =', Ls[1], 'L- =', Ls[-1])
    for spec in sys.argv[2:]:
        N, mode, count = spec.split(':')
        N, count = int(N), int(count)
        for it in range(count):
            if mode == 'u':
                basis = f4.random_self_dual(N, rng)
            elif mode == 's':
                basis = gen.seeded(N, rng, rng.randrange(1, N // 2 + 1))
            else:
                basis = gen.planted(N, rng, gen.random_kinds(N, rng, leave=rng.choice([0, 1, 2, 3, 4])))
            found, minw, dist, comps = comp.analyse(basis, N)
            if minw == 2:
                tag = 'weight2'
            elif N >= 12 and any(t in ('SD6', 'SD8') for t, _ in comps):
                tag = 'factor68'
            else:
                tag = 'reduced'
            stats['codes', N, tag] += 1
            analyse(basis, N, stats, bad, tag)
        print(f'{spec} done t={time.time()-t0:.0f}s', flush=True)
    for k, v in sorted(stats.items(), key=str):
        print('  ', k, v)
    print('codes with a negative L or a violated bound:', len(bad))
    seen = Counter()
    for b in bad:
        key = (b[0], b[1]) if b[0] != 'BOUND VIOLATED' else b[0]
        seen[key] += 1
        if seen[key] <= 2:
            print('  ', b[:7])


if __name__ == '__main__':
    main()
