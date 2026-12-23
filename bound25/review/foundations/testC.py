"""Claim C (Section 4, permitted columns and the cap), tested on real codes with a random
subset of the tetrad components marked.  The project's System (columns), read_row (rows) and
coverage (case list) are the objects under test; everything on the code side is independent.

usage: testC.py <seed> <spec> ...   spec = N:mode:count  (mode s seeded, p planted, u uniform)
"""
import sys, random, time, os
from collections import Counter
from math import comb
from itertools import product

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'proj'))
sys.dont_write_bytecode = True
import f4, comp, gen
from testD import tables, eval_M, eval_T
import split_bounds, check_bounds, coverage


def span_basis(words, n):
    return list(f4.rref(words, n)[0]) if words else []


def main():
    seed = int(sys.argv[1])
    rng = random.Random(seed)
    stats = Counter()
    problems = []
    t0 = time.time()
    for spec in sys.argv[2:]:
        N, mode, count = spec.split(':')
        N, count = int(N), int(count)
        done = tried = 0
        while done < count and tried < 60 * count:
            tried += 1
            if mode == 'u':
                basis = f4.random_self_dual(N, rng)
            elif mode == 's':
                basis = gen.seeded(N, rng, rng.randrange(1, N // 2 + 1))
            else:
                basis = gen.planted(N, rng, gen.random_kinds(N, rng, leave=rng.choice([0, 1, 2, 3, 4])))
            found, minw, dist, comps = comp.analyse(basis, N)
            if minw < 4 or any(t in ('SD6', 'SD8', 'OTHER') for t, _ in comps):
                continue
            done += 1
            n = N - 1
            name = lambda t: t.lower()
            rootc = [c for c in comps if c[1]['site_mask'] & 1]
            others = [c for c in comps if not c[1]['site_mask'] & 1]
            root_name = name(rootc[0][0]) if rootc else 's1'
            case = (root_name, tuple(sorted((name(t) for t, _ in others), key=split_bounds.block_size)))
            if n <= 23:
                stats['case_listed'] += case in set(coverage.cases(n))
                stats['case_checked'] += 1
            # choose marks
            rng.shuffle(others)
            marked, unmarked = [], []
            for c in others:
                (marked if rng.random() < 0.5 and len(marked) < 3 else unmarked).append(c)
            marks = [root_name]
            groups = [1, (rootc[0][1]['site_mask'] & ~1) if rootc else 0]
            Uwords = []
            if rootc:
                Uwords += [f4.from_masks(*found[s][0], N) for s in rootc[0][1]['sups']]
            # optionally merge two unmarked non-root D4 blocks into an r8 group
            d4s = [c for c in unmarked if c[0] == 'D4']
            if len(d4s) >= 2 and rng.random() < 0.6:
                a, b = d4s[0], d4s[1]
                unmarked = [c for c in unmarked if c is not a and c is not b]
                marks.append('r8')
                groups.append(a[1]['site_mask'] | b[1]['site_mask'])
                for c in (a, b):
                    Uwords += [f4.from_masks(*found[s][0], N) for s in c[1]['sups']]
                stats['r8_used'] += 1
            for t, info in marked:
                marks.append(name(t))
                groups.append(info['site_mask'])
                Uwords += [f4.from_masks(*found[s][0], N) for s in info['sups']]
            used = 0
            for g in groups:
                assert not used & g
                used |= g
            rest_mask = ((1 << N) - 1) & ~used
            groups.append(rest_mask)
            marks = tuple(marks)
            stats['marks', len(marks) - 1, bool(unmarked)] += 1
            stats['rootblock', marks[0]] += 1
            for mk in marks[1:]:
                stats['markedblock', mk] += 1
            for t_, _i in unmarked:
                stats['unmarkedblock', t_.lower()] += 1
            # negative control: pretend the root lies in no tetrad although it does
            if rootc and stats['control_tried'] < 150:
                stats['control_tried'] += 1
                ctl = split_bounds.System(n, ('s1',), 4)
                cidx = {tuple(sorted(col)) for col in check_bounds.expand(ctl)}
                gm = [1, 0, ((1 << N) - 1) & ~1]
                miss = 0
                for lo, hi in f4.enum_masks(basis):
                    s_ = lo | hi
                    if ((tuple((s_ & g).bit_count() for g in gm), 1),) not in cidx:
                        miss += 1
                stats['control_detected'] += (miss > 0)
            Ub = span_basis(Uwords, N)
            compl = []
            for b in basis:
                if f4.rank(Ub + compl + [b], N) > len(Ub) + len(compl):
                    compl.append(b)
            assert len(Ub) + len(compl) == N // 2
            # block masks for 'zero local coset' tests (root block = root + its rest)
            blocks = [groups[0] | groups[1]] + groups[2:-1]
            unmarked_tetrads = sum(info['tetrads'] for _, info in unmarked)
            # enumerate cosets of the marked subcode
            Ulist = list(f4.enum_masks(Ub)) if Ub else [(0, 0)]
            cosets = []
            F = Counter()
            for clo, chi in (f4.enum_masks(compl) if compl else [(0, 0)]):
                en = Counter()
                zero_on = [False] * len(blocks)
                for ulo, uhi in Ulist:
                    s = (clo ^ ulo) | (chi ^ uhi)
                    en[tuple((s & g).bit_count() for g in groups)] += 1
                    for i, bm in enumerate(blocks):
                        if not s & bm:
                            zero_on[i] = True
                least = min(sum(k) for k in en)
                cosets.append((en, least, zero_on))
                F.update(en)
            # C1/C2: cosets of least weight four
            four = [c for c in cosets if c[1] == 4]
            for en, least, zero_on in four:
                stats['least4_cosets'] += 1
                if not all(zero_on):
                    stats['least4_nonzero_local'] += 1
                    problems.append(('least-4 coset with nonzero local coset', N, marks, basis))
            if len(four) != 3 * unmarked_tetrads:
                stats['cap_count_mismatch'] += 1
                problems.append(('cap count', N, marks, len(four), unmarked_tetrads, basis))
            # C3: every coset is a permitted column of the project's System
            try:
                system = split_bounds.System(n, marks, 4)
            except Exception as e:           # pragma: no cover
                problems.append(('System failed', N, marks, repr(e)))
                continue
            assert list(system.sizes) == [g.bit_count() for g in groups], (system.sizes, groups)
            columns = list(check_bounds.expand(system))
            index = {}
            for i, col in enumerate(columns):
                key = tuple(sorted(col))
                assert key not in index, 'duplicate columns'
                index[key] = i
            v = [0] * system.dim
            missing = 0
            for en, least, zero_on in cosets:
                key = tuple(sorted(en.items()))
                if key in index:
                    v[index[key]] += 1
                else:
                    missing += 1
            stats['cosets'] += len(cosets)
            if missing:
                stats['cosets_not_permitted'] += missing
                full = split_bounds.System(n, marks, 0)
                fidx = {tuple(sorted(col)) for col in check_bounds.expand(full)}
                bad_profile = sum(tuple(sorted(en.items())) not in fidx for en, _, _ in cosets)
                problems.append(('coset not among permitted columns', N, marks, missing,
                                 'not even in unfiltered system:', bad_profile, basis))
                continue
            assert sum(v) == len(cosets) and v[system.unit.index(1)] == 1
            stats['systems'] += 1
            stats['columns'] += system.dim
            # cap row with the exact number of unmarked tetrads; applicability in coverage.py
            row = check_bounds.read_row(system, columns, unmarked_tetrads, 'C')
            capval = sum(a * b for a, b in zip(v, row))
            if capval != 0:
                stats['cap_row_not_tight'] += 1
                problems.append(('cap row value', capval, N, marks))
            if n <= 23:
                ok = coverage.applies(n, marks, 4, unmarked_tetrads, case)
                ok2 = unmarked_tetrads == 0 or not coverage.applies(n, marks, 4, unmarked_tetrads - 1, case)
                stats['applies_ok'] += ok and ok2
                stats['applies_checked'] += 1
            # C4: rows of Section 5 through read_row versus direct enumeration
            sizes = list(system.sizes)
            K4, K2 = tables(4, sizes), tables(2, sizes)
            alljs = list(product(*(range(s + 1) for s in sizes)))
            for j in (alljs if len(alljs) <= 60 else rng.sample(alljs, 60)):
                nm = ','.join(map(str, j))
                rM = sum(a * b for a, b in zip(v, check_bounds.read_row(system, columns, None, 'M' + nm)))
                rT = sum(a * b for a, b in zip(v, check_bounds.read_row(system, columns, None, 'T' + nm)))
                dM = eval_M(F, sizes, N, j, K4)
                dT = eval_T(F, sizes, N, j, K2)
                stats['rows_checked'] += 2
                if rM != dM or rM != 0:
                    stats['M_row_bad'] += 1
                    problems.append(('M row', N, marks, j, rM, dM))
                if rT != dT or rT < 0:
                    stats['T_row_bad'] += 1
                    problems.append(('T row', N, marks, j, rT, dT))
            # C5: target coefficients L_{s,k}
            m = n // 2
            A = [0] * (m + 1)
            B = [0] * (m + 1)
            for w, c in F.items():
                tot = sum(w)
                if w[0]:
                    B[(tot - 2) // 2] += c
                else:
                    A[tot // 2] += c
            for sign in (1, -1):
                p = [(-1) ** j * 7 ** (m - j) * (3 * A[j] + sign * B[j]) for j in range(m + 1)]
                for k in range(m + 1):
                    L = sum(comb(m - j, k - j) * p[j] for j in range(k + 1))
                    Ls = sum(a * b for a, b in zip(v, system.coefficient(sign, k)))
                    polys = []
                    for j in range(m + 1):
                        a_, b_ = system.count(0, 2 * j), system.count(1, 2 * j + 2)
                        polys.append([(-1) ** j * 7 ** (m - j) * (3 * x + sign * y) for x, y in zip(a_, b_)])
                    Lc = sum(v[i] * sum(comb(m - j, k - j) * polys[j][i] for j in range(k + 1))
                             for i in range(system.dim))
                    stats['L_checked'] += 1
                    if not (L == Ls == Lc):
                        stats['L_mismatch'] += 1
                        problems.append(('L mismatch', N, marks, sign, k, L, Ls, Lc))
                    if L < 0:
                        stats['L_negative'] += 1
                        problems.append(('NEGATIVE L', N, marks, sign, k, L, basis))
        print(f'{spec}: tried {tried}, used {done}, t={time.time()-t0:.0f}s', flush=True)
    print(dict(sorted(stats.items(), key=str)))
    print('PROBLEMS:', len(problems))
    for p in problems[:8]:
        print('  ', p)


if __name__ == '__main__':
    main()
