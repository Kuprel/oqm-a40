"""Extra (Section 4, last paragraph): the 'w6' line profiles on real tetrad-free codes.
For a code of minimum weight >= 6 pick a weight-six word, take U = its span, and check that every
coset of U is one of the columns of the project's System with marks ('w6',) (root in the word) or
('s1','w6') (root outside), minimum 6.  Also cross-check M/T rows through read_row.

usage: testW6.py <seed> N:count ...
"""
import sys, random, time, os
from collections import Counter
from itertools import product

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'proj'))
import f4
from testD import tables, eval_M, eval_T
import split_bounds, check_bounds


def main():
    rng = random.Random(int(sys.argv[1]))
    stats = Counter()
    problems = []
    t0 = time.time()
    for spec in sys.argv[2:]:
        N, count = map(int, spec.split(':'))
        n = N - 1
        done = tried = 0
        while done < count and tried < 80 * count:
            tried += 1
            basis = f4.random_self_dual(N, rng)
            six_in, six_out = [], []
            minw = N
            for lo, hi in f4.enum_masks(basis):
                s = lo | hi
                w = s.bit_count()
                if 0 < w < minw:
                    minw = w
                    if minw < 6:
                        break
                if w == 6:
                    (six_in if s & 1 else six_out).append((lo, hi))
            if minw != 6:
                continue
            want_in = (done % 2 == 0)
            pool = six_in if (want_in and six_in) or not six_out else six_out
            lo, hi = rng.choice(pool)
            word = f4.from_masks(lo, hi, N)
            supp = lo | hi
            inside = bool(supp & 1)
            if inside:
                marks = ('w6',)
                groups = [1, supp & ~1, ((1 << N) - 1) & ~supp]
            else:
                marks = ('s1', 'w6')
                groups = [1, 0, supp, ((1 << N) - 1) & ~supp & ~1]
            done += 1
            stats['six-in' if inside else 'six-out', N] += 1
            system = split_bounds.System(n, marks, 6)
            assert list(system.sizes) == [g.bit_count() for g in groups]
            columns = list(check_bounds.expand(system))
            index = {tuple(sorted(col)): i for i, col in enumerate(columns)}
            compl = []
            for b in basis:
                if f4.rank([word] + compl + [b], N) > 1 + len(compl):
                    compl.append(b)
            assert len(compl) == N // 2 - 1
            Ulist = list(f4.enum_masks([word]))
            v = [0] * system.dim
            F = Counter()
            missing = 0
            for clo, chi in f4.enum_masks(compl):
                en = Counter()
                for ulo, uhi in Ulist:
                    s = (clo ^ ulo) | (chi ^ uhi)
                    en[tuple((s & g).bit_count() for g in groups)] += 1
                F.update(en)
                key = tuple(sorted(en.items()))
                if key in index:
                    v[index[key]] += 1
                else:
                    missing += 1
            stats['cosets'] += 4 ** (N // 2 - 1)
            if missing:
                stats['cosets_not_in_system'] += missing
                problems.append(('missing', N, marks, missing, basis))
                continue
            sizes = list(system.sizes)
            K4, K2 = tables(4, sizes), tables(2, sizes)
            alljs = list(product(*(range(s + 1) for s in sizes)))
            for j in rng.sample(alljs, min(40, len(alljs))):
                nm = ','.join(map(str, j))
                rM = sum(a * b for a, b in zip(v, check_bounds.read_row(system, columns, None, 'M' + nm)))
                rT = sum(a * b for a, b in zip(v, check_bounds.read_row(system, columns, None, 'T' + nm)))
                stats['rows_checked'] += 2
                if rM != 0 or rM != eval_M(F, sizes, N, j, K4):
                    problems.append(('M row', N, marks, j))
                if rT < 0 or rT != eval_T(F, sizes, N, j, K2):
                    problems.append(('T row', N, marks, j))
        print(f'{spec}: tried {tried}, used {done}, t={time.time()-t0:.0f}s', flush=True)
    print(dict(sorted(stats.items(), key=str)))
    print('PROBLEMS:', len(problems))
    for p in problems[:5]:
        print('  ', p)


if __name__ == '__main__':
    main()
