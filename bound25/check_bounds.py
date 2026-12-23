#!/usr/bin/env python3
"""Replay the signed-enumerator proof with standard-library integers only."""
from collections import defaultdict
from functools import lru_cache
from itertools import product
from pathlib import Path
from math import comb
import json
import sys

from coverage import applies, cases
from split_bounds import System


def require(ok, message):
    if not ok:
        raise ValueError(message)


@lru_cache(None)
def kernel(q, n, j, w):
    # Coefficient of z^j in (1-z)^w (1+(q-1)z)^(n-w).
    poly = [1]
    for a in range(n):
        b = -1 if a < w else q-1
        poly = [x+b*y for x, y in zip(poly+[0], [0]+poly)]
    return poly[j]


def expand(system):
    """Use physical weight tuples directly, without factored transform tables."""
    for ids in system.columns:
        column = []
        for factors in product(*(part[1][i].items() for part, i in zip(system.parts, ids))):
            weights, mult = (), 1
            for key, v in factors:
                weights += key
                mult *= v
            column.append((weights, mult))
        yield column


def read_row(system, columns, cap, name):
    if name == 'C':
        require(cap is not None, 'unexpected unmarked tetrad bound')
        return [3*cap*x-y for x, y in zip(system.unit, system.a4)]
    if name.startswith('V'):
        i = int(name[1:])
        require(0 <= i < system.dim, 'unknown variable')
        return [int(i == j) for j in range(system.dim)]
    require(name[0] in ('M', 'T'), 'unknown inequality')
    indices = list(map(int, name[1:].split(',')))
    require(len(indices) == len(system.sizes) and
            all(0 <= j <= n for j, n in zip(indices, system.sizes)), 'bad index')
    pos = tuple(indices)
    q = 4 if name.startswith('M') else 2
    result = []
    for terms in columns:
        value = 0
        for weights, mult in terms:
            term = mult
            for n, j, w in zip(system.sizes, pos, weights):
                term *= kernel(q, n, j, w)
            if q == 4 and pos == weights:
                term -= (2**system.N) * mult
            if q == 2:
                half = sum(weights)//2
                term *= (-1)**half * 3**(system.N//2-half)
            value += term
        result.append(value)
    return result


def check_system(n, marks, minimum, cap, proofs, system=None):
    s = system if system is not None else System(n, marks, minimum)
    m = n//2
    require(len(proofs) == 2*(m+1) and any(s.unit), 'incomplete system')
    columns = list(expand(s))
    cache = {}
    tests = 0
    for sign in (1, -1):
        # Directly use the unextended code and its three logical cosets.
        # These target vectors are computed independently of find_bounds.py.
        polys = []
        for j in range(m+1):
            a, b = s.count(0, 2*j), s.count(1, 2*j+2)
            polys.append([(-1)**j * 7**(m-j) * (3*x + sign*y) for x, y in zip(a, b)])
        for k in range(m+1):
            proof = proofs[k if sign == 1 else m+1+k]
            den = proof[0]
            require(type(den) is int and den > 0, 'bad scale')
            lhs = [0]*s.dim
            for name, mult in proof[1:]:
                require(type(name) is str and type(mult) is int and
                        (name.startswith('M') or mult > 0), 'invalid multiplier')
                if name not in cache:
                    cache[name] = read_row(s, columns, cap, name)
                lhs = [x + mult*y for x, y in zip(lhs, cache[name])]
            rhs = [den * sum(comb(m-j, k-j)*polys[j][i] for j in range(k+1))
                   for i in range(s.dim)]
            require(lhs == rhs, f'identity failed at n={n}, {marks}, sign={sign}, k={k}')
            tests += 1
    return tests, tests*s.dim


def check(path):
    data = json.loads(Path(path).read_text())
    grouped = defaultdict(list)
    for n, marks, minimum, cap, proofs in data:
        require(type(n) is int and n in range(1, 24, 2), 'invalid size')
        require(marks and all(type(x) is str for x in marks), 'invalid marks')
        require(cap is None or type(cap) is int and cap >= 0, 'bad cap')
        require(type(minimum) is int, 'bad distance')
        grouped[n].append((tuple(marks), minimum, cap, proofs))
    nc = ni = scales = 0
    for n in range(1, 24, 2):
        todo = set(cases(n))
        count = len(todo)
        for marks, minimum, cap, proofs in grouped[n]:
            covered = {c for c in todo if applies(n, marks, minimum, cap, c)}
            require(covered, f'inapplicable or redundant certificate {n}, {marks}')
            nr, nv = check_system(n, marks, minimum, cap, proofs)
            ni += nr
            scales += nv
            todo -= covered
        require(not todo, f'missing cases for n={n}: {sorted(todo)[:3]}')
        nc += count
        print(f'n={n:2}  cases={count:3}  systems={len(grouped[n]):2}', flush=True)
    print(f'Passed {nc} cases, {len(data)} systems, {ni} identities and '
          f'{scales} integer coefficient comparisons.')


if __name__ == '__main__':
    check(sys.argv[1] if len(sys.argv) > 1 else Path(__file__).with_name('bounds.json'))
