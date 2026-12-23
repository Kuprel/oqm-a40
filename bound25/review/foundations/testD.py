"""Claim D: split MacWilliams identity (i) and pure-state inequality (ii), by enumeration.

usage: testD.py <seed> <count per length>
"""
import sys, random, time
from itertools import product
from collections import Counter
import f4, gen


def split_enum(basis, masks):
    F = Counter()
    for lo, hi in f4.enum_masks(basis):
        s = lo | hi
        F[tuple((s & m).bit_count() for m in masks)] += 1
    return F


def tables(q, sizes):
    return [[[f4.kraw(q, n, j, w) for w in range(n + 1)] for j in range(n + 1)] for n in sizes]


def eval_M(F, sizes, N, j, K4):
    tot = 0
    for w, c in F.items():
        term = c
        for i in range(len(sizes)):
            term *= K4[i][j[i]][w[i]]
            if not term:
                break
        tot += term
    return tot - (2 ** N) * F.get(j, 0)


def eval_T(F, sizes, N, j, K2, signed=True):
    tot = 0
    for w, c in F.items():
        term = c
        for i in range(len(sizes)):
            term *= K2[i][j[i]][w[i]]
            if not term:
                break
        if term:
            half = sum(w) // 2
            term *= 3 ** (N // 2 - half)
            if signed and half % 2:
                term = -term
            tot += term
    return tot


def random_partition(N, rng):
    b = rng.randrange(2, 5)
    while True:
        lab = [rng.randrange(b) for _ in range(N)]
        if rng.random() < 0.4:            # often make one group a single site (a root)
            lab = [0] + [rng.randrange(1, b) for _ in range(N - 1)]
        if len(set(lab)) == b:
            break
    masks = [sum(1 << i for i in range(N) if lab[i] == g) for g in range(b)]
    return masks


def main():
    seed, count = int(sys.argv[1]), int(sys.argv[2])
    rng = random.Random(seed)
    t0 = time.time()
    stats = Counter()
    worst = None
    fails = []
    for N in (10, 12, 14):
        for it in range(count):
            mode = it % 3
            if mode == 0:
                basis = f4.random_self_dual(N, rng)
            elif mode == 1:
                basis = gen.seeded(N, rng, rng.randrange(1, N // 2 + 1))
            else:
                basis = gen.planted(N, rng, gen.random_kinds(N, rng, leave=rng.choice([0, 1, 2, 3])))
            for _ in range(2):
                masks = random_partition(N, rng)
                sizes = [m.bit_count() for m in masks]
                F = split_enum(basis, masks)
                assert sum(F.values()) == 2 ** N
                K4, K2 = tables(4, sizes), tables(2, sizes)
                tsum = 0
                for j in product(*(range(n + 1) for n in sizes)):
                    stats['M_rows'] += 1
                    if eval_M(F, sizes, N, j, K4) != 0:
                        stats['M_fail'] += 1
                        fails.append(('M', N, basis, masks, j))
                    t = eval_T(F, sizes, N, j, K2)
                    tsum += t
                    stats['T_rows'] += 1
                    if t < 0:
                        stats['T_neg'] += 1
                        fails.append(('T', N, basis, masks, j, t))
                    elif t == 0:
                        stats['T_zero'] += 1
                    # sensitivity: the same sum without the (-1)^{|w|/2} sign
                    if eval_T(F, sizes, N, j, K2, signed=False) < 0:
                        stats['unsigned_T_neg'] += 1
                # sum over all sign patterns of <eps|Pi|eps> is 1
                if tsum != 2 ** N * 3 ** (N // 2):
                    stats['T_total_fail'] += 1
                stats['instances', N] += 1
                stats['groups', len(sizes)] += 1
            # negative control: drop one generator (self-orthogonal, not self-dual): identity (i) must fail
            if it < 5:
                sub = basis[:-1]
                masks = random_partition(N, rng)
                sizes = [m.bit_count() for m in masks]
                F = split_enum(sub, masks)
                K4 = tables(4, sizes)
                bad = sum(eval_M(F, sizes, N, j, K4) != 0 for j in product(*(range(n + 1) for n in sizes)))
                stats['control_instances'] += 1
                stats['control_instances_with_M_failure'] += (bad > 0)
        print(f'N={N} done, t={time.time()-t0:.0f}s', flush=True)
    print(dict(sorted(stats.items(), key=str)))
    print('failures:', len(fails))
    for f in fails[:5]:
        print('  ', f)


if __name__ == '__main__':
    main()
