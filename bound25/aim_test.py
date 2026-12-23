"""Aim the tests on real codes at the minimum-four systems not reached before.

For a wanted system, plant the root block and the other blocks of a layout
that the proof assigns to it, complete to a random Hermitian self-dual code of
length 26, and evaluate the certificate on that code: every coset must have a
kept column, the split MacWilliams rows must vanish, every inequality row
(the cap included, whether or not a proof uses it) must be nonnegative, and
each identity must reproduce the directly computed coefficient.

The completion may add tetrads, so the layout reached can differ from the one
planted. Whatever layout results is tested, and the log records which system
it was. This is a test, not part of the proof.
"""
import gzip
import json
import random
import sys
import time

from check_bounds import expand, read_row
from coverage import applies, cases
from refine import plans, system
import model_test as mt

PLANS = list(plans())


def first_cases():
    out = {}
    for case in cases(25):
        for j, (marks, minimum, cap, exclude) in enumerate(PLANS):
            if minimum != 4:
                break
            if applies(25, marks, 4, cap, case):
                out.setdefault(j, []).append(case)
                break
    return out


def evaluate(basis, root, proofs):
    comps, sixes = mt.classify(basis)
    root_kind = next((k for k, s, _ in comps if root in s), 's1')
    others = tuple(sorted((k for k, s, _ in comps if root not in s), key=mt.block_size))
    case = mt.CASE_OF.get((root_kind, tuple(sorted(others))))
    if case is None:
        raise ArithmeticError(f'layout {root_kind}, {others} is not in the case list')
    a, b = mt.enumerator(basis, root)
    direct = mt.bernstein(a, b)
    if min(direct) < 0:
        raise ArithmeticError('BOUND VIOLATED')
    rows = []
    for marks, minimum, cap, exclude, groups, sub in mt.choose_marks(case, comps, root, sixes):
        plan = (marks, minimum, cap, exclude)
        j = mt.INDEX[plan]
        s = system(marks, minimum, exclude)
        if tuple(len(g) for g in groups) != tuple(s.sizes):
            raise ArithmeticError(f'group sizes differ from {s.sizes}')
        columns = list(expand(s))
        index = {}
        for i, col in enumerate(columns):
            index.setdefault(frozenset(col), i)
        counts = [0]*s.dim
        for col, c in mt.coset_profiles(basis, sub, groups).items():
            if col not in index:
                raise ArithmeticError(f'DROPPED COLUMN OCCURS for plan {j}: {sorted(col)[:6]}')
            counts[index[col]] += c
        cache = {}
        used = {'M': 0, 'T': 0, 'V': 0, 'C': 0}
        if cap is not None:
            value = sum(x*y for x, y in zip(read_row(s, columns, cap, 'C'), counts))
            if value < 0:
                raise ArithmeticError(f'cap row is {value} on a code, plan {j}')
        for proof, target in zip(proofs[j], direct):
            total = 0
            for name, mult in proof[1:]:
                if name not in cache:
                    row = read_row(s, columns, cap, name)
                    value = sum(x*y for x, y in zip(row, counts))
                    if name[0] == 'M' and value != 0:
                        raise ArithmeticError(f'MacWilliams row {name} is {value} on a code')
                    if name[0] != 'M' and value < 0:
                        raise ArithmeticError(f'inequality {name} is {value} on a code')
                    cache[name] = value
                    used[name[0]] += 1
                total += mult*cache[name]
            if total != proof[0]*target:
                raise ArithmeticError(f'identity does not reproduce the coefficient, plan {j}')
        rows.append(dict(plan=j, marks=marks, cap=cap, layout=[root_kind, list(others)],
                         cosets=sum(counts), columns_used=sum(1 for c in counts if c),
                         rows=used, least_coefficient=str(min(direct))))
    return rows


def main(seed, worker, workers, tries, dest, wanted):
    with gzip.open('bounds25.jsonl.gz', 'rt') as f:
        proofs = [json.loads(line)[4] for line in f]
    first = first_cases()
    targets = wanted[worker::workers]
    with open(dest, 'a') as f:
        def log(row):
            f.write(json.dumps(row)+'\n')
            f.flush()
        for target in targets:
            rng = random.Random(1000003*seed+7919*target+worker)
            pool = list(first[target])
            rng.shuffle(pool)
            for t in range(tries):
                root, others = pool[t % len(pool)]
                recipe = dict(blocks=list(others))
                if root != 's1':
                    recipe['rooted'] = root
                start = time.time()
                try:
                    basis = mt.complete(mt.plant(recipe, rng), rng)
                    rows = evaluate(basis, 0, proofs)
                except mt.Skip as e:
                    log(dict(target=target, skip=str(e), planted=[root, list(others)]))
                    continue
                for r in rows:
                    r.update(target=target, planted=[root, list(others)],
                             seconds=round(time.time()-start, 1))
                    log(r)
                if any(r['plan'] == target for r in rows):
                    break


if __name__ == '__main__':
    main(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5],
         [int(x) for x in sys.argv[6].split(',')])
