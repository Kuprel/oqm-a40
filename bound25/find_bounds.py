"""Find integer certificates. Replay with check_bounds.py (no solver)."""
from math import gcd
from pathlib import Path
import json
import os

os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import numpy as np
from scipy.optimize import linprog
from flint import fmpz_mat as Mat

from split_bounds import System


def independent(rows):
    """Indices of independent rows in their original order."""
    t, _, rank = Mat(rows).transpose().rref()
    pivots = []
    for i in range(rank):
        j = pivots[-1]+1 if i else 0
        while not t[i, j]:
            j += 1
        pivots.append(j)
    return pivots


def exact(target, eqs, names, rows, subset):
    """Solve the proposed linear identity anew over the rationals."""
    selected = eqs + [(names[j], rows[j]) for j in subset]
    matrix = [list(row) for _, row in selected]
    left = Mat(matrix)
    if left.nrows() == left.ncols():
        try:
            num, den = left.transpose().solve(Mat([target]).transpose()).numer_denom()
        except ZeroDivisionError:
            return None
    else:
        piv = independent(left.transpose().tolist())
        if len(piv) != len(matrix):
            return None
        square = Mat([[r[j] for j in piv] for r in matrix])
        num, den = square.transpose().solve(Mat([[target[j]] for j in piv])).numer_denom()
    if num.transpose()*left != den * Mat([target]) or den <= 0:
        return None
    result = [int(den)]
    for i, (name, _) in enumerate(selected):
        x = int(num[i, 0])
        if i >= len(eqs) and x < 0:
            return None
        if x:
            result.append([name, x])
    return result


def label(prefix, pos):
    return prefix + ','.join(str(j) for part in pos for j in part)


class Search:
    def __init__(self, n, marks, minimum, system=None):
        self.sys = s = system if system is not None else System(n, marks, minimum)
        self.key = (n, marks, minimum)
        ps = list(s.positions(4))
        a = [s.row(p, 4) for p in ps]
        self.eqs = [(label('M', ps[i]), a[i]) for i in independent(a)]
        if len(self.eqs) == s.dim:
            self.basis = None
            return
        if self.eqs:
            b, d = Mat([r for _, r in self.eqs]).nullspace()
            ns = b.transpose().tolist()[:d]
            g = gcd(*(gcd(*v) for v in ns))
            self.basis = Mat([[x//g for x in v] for v in ns]).transpose()
        else:
            self.basis = Mat([[int(i == j) for j in range(s.dim)] for i in range(s.dim)])
        self.names = ['V'+str(i) for i in range(s.dim)]
        self.rows = [[int(i == j) for j in range(s.dim)] for i in range(s.dim)]
        for p in s.positions(2):
            self.names.append(label('T', p))
            self.rows.append(s.row(p, 2))
        self.proj = np.array((Mat(self.rows)*self.basis).tolist(), float)

    def prove(self, sign, cap, k):
        s = self.sys
        goal = s.coefficient(sign, k)
        if self.basis is None:
            return exact(goal, self.eqs, [], [], [])
        names, rows, projected = self.names, self.rows, self.proj
        if cap is not None:
            limit = [3*cap*u-v for u, v in zip(s.unit, s.a4)]
            rows = self.rows + [limit]
            names = self.names + ['C']
            projected = np.vstack([projected, np.array((Mat([limit])*self.basis).tolist(), float)])
        y = np.array((Mat([goal])*self.basis).tolist()[0], float)
        if not np.any(y):
            return exact(goal, self.eqs, names, rows, [])
        y /= max(abs(y))
        h = projected / np.maximum(abs(projected).max(1), 1)[:, None]
        for method in ('highs-ds', 'highs-ipm'):
            result = linprog(np.ones(len(h)), A_eq=h.T, b_eq=y, method=method,
                             options={'primal_feasibility_tolerance': 1e-9,
                                      'dual_feasibility_tolerance': 1e-9})
            if not result.success:
                continue
            support = [i for i, x in enumerate(result.x) if x > 1e-11]
            proof = exact(goal, self.eqs, names, rows, support)
            if proof:
                return proof
        return None

    def certificate(self, cap):
        proofs = []
        for sign in (1, -1):
            for k in range(self.sys.N//2):
                proof = self.prove(sign, cap, k)
                if proof is None:
                    raise ArithmeticError(f'No identity for {self.key}, {sign}, k={k}')
                proofs.append(proof)
        return [*self.key, cap, proofs]


def generate(path):
    plans = json.loads(Path(__file__).with_name('plans.json').read_text())
    rows = []
    for n, marks, minimum, cap in plans:
        if not rows or n != rows[-1][0]:
            print(f'Generating for n={n}', flush=True)
        rows.append(Search(n, tuple(marks), minimum).certificate(cap))
    compact = (json.dumps(row, separators=(',', ':')) for row in rows)
    with path.open('x') as out:
        out.write('[\n'+',\n'.join(compact)+'\n]\n')


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path, help='new JSON file for regenerated certificates')
    dest = parser.parse_args().output
    if dest.exists():
        parser.error(f'{dest} already exists')
    generate(dest)
