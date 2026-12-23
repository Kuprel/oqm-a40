"""Evaluate the n=25 certificates on actual codes of length 26.

For each code the actual coset counts are inserted in every row a proof uses:
the split MacWilliams rows must vanish, the pure-state rows, variable bounds
and cap must be nonnegative, and each identity must reproduce the Bernstein
coefficient computed directly from the weight enumerator of the code.

The first code is the five-qubit code concatenated with itself, where the
bound is attained at the threshold. This is a test, not part of the proof.
"""
import gzip
import json
import random
import sys

from check_bounds import expand, read_row
from refine import system
import model_test as mt
from model_test import MUL, N, M


def e5_rows():
    return [(1, 1, 1, 1, 0), (0, 1, 2, 3, 1)]


def logical(rows, size):
    """A word orthogonal to the rows, outside their span, of odd weight."""
    from itertools import product
    span = {(0,)*size}
    for r in rows:
        span = {tuple(a ^ MUL[c][b] for a, b in zip(w, r)) for w in span for c in range(4)}
    for v in product(range(4), repeat=size):
        if v in span or sum(1 for a in v if a) % 2 == 0:
            continue
        if all(not _herm(r, v) for r in rows):
            return v
    raise ArithmeticError('no logical word')


def _herm(x, y):
    s = 0
    for a, b in zip(x, y):
        s ^= MUL[MUL[a][a]][b]
    return s


def concatenated():
    """Extended code of the 25-qubit five-qubit concatenation. Site 0 is the root."""
    inner = e5_rows()
    v = logical(inner, 5)

    def lift(word):
        out = [0]
        for a in word:
            out += [MUL[a][b] for b in v]
        return tuple(out)
    rows = []
    for i in range(5):
        for r in inner:
            w = [0]*N
            w[1+5*i:6+5*i] = r
            rows.append(tuple(w))
    rows += [lift(r) for r in inner]
    top = list(lift(logical(inner, 5)))
    top[0] = 1
    rows.append(tuple(top))
    for a in rows:
        for b in rows:
            if _herm(a, b):
                raise ArithmeticError('concatenated code is not self-orthogonal')
    if mt.rank(rows) != 13:
        raise ArithmeticError('wrong dimension')
    return rows


def evaluate(basis, root, proofs, report):
    comps, sixes = mt.classify(basis)
    root_kind = next((k for k, s, _ in comps if root in s), 's1')
    others = tuple(sorted((k for k, s, _ in comps if root not in s), key=mt.block_size))
    case = mt.CASE_OF[root_kind, tuple(sorted(others))]
    a, b = mt.enumerator(basis, root)
    direct = mt.bernstein(a, b)
    for marks, minimum, cap, exclude, groups, sub in mt.choose_marks(case, comps, root, sixes):
        plan = (marks, minimum, cap, exclude)
        j = mt.INDEX[plan]
        s = system(marks, minimum, exclude)
        columns = list(expand(s))
        index = {}
        for i, col in enumerate(columns):
            index.setdefault(frozenset(col), i)
        counts = [0]*s.dim
        actual = mt.coset_profiles(basis, sub, groups)
        for col, c in actual.items():
            counts[index[col]] += c
        cache = {}
        used = {'M': 0, 'T': 0, 'V': 0, 'C': 0}
        slack = None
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
            if target < 0:
                raise ArithmeticError('BOUND VIOLATED')
        report(dict(plan=j, marks=marks, exclude=exclude, cosets=sum(counts),
                    columns_used=sum(1 for c in counts if c), rows=used,
                    least_coefficient=str(min(direct)), endpoint=[str(direct[M]), str(direct[2*M+1])]))


def main(seed):
    with gzip.open('bounds25.jsonl.gz', 'rt') as f:
        proofs = [json.loads(line)[4] for line in f]

    def report(row):
        print(json.dumps(row), flush=True)
    if seed == 0:
        print('concatenated five-qubit code', flush=True)
        evaluate(concatenated(), 0, proofs, report)
        return
    rng = random.Random(seed)
    recipes = [dict(six=(), pair=True), dict(six=()), dict(), dict(blocks=['d4']*2, six=(2, 3)),
               dict(blocks=['d6'], six=(4,)), dict(blocks=['d4']*2, six=()),
               dict(blocks=['d4']*5+['e5']), dict(rooted='d6'), dict(rooted='e5', blocks=['d4']),
               dict(blocks=['d4']*6, six=(2, 2)), dict(blocks=['d6']*4), dict(rooted='d4')]
    for recipe in recipes[seed-1::4]:
        print('recipe', recipe, flush=True)
        try:
            basis = mt.complete(mt.plant(recipe, rng), rng)
            evaluate(basis, 0, proofs, report)
        except mt.Skip as e:
            print('skipped:', e, flush=True)


if __name__ == '__main__':
    main(int(sys.argv[1]))
