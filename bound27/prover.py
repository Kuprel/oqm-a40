"""Find integer certificates for one system. Replay needs none of this.

A certificate for a target row g is an identity

    d * g = sum_i lam_i * R_i      (lam_i >= 0 on inequality rows)

over the columns of the system. The search looks at the scaled linear program

    minimize g.v   subject to   M v = 0,  T v >= 0,  v >= 0,  v[unit] = 1

in floating point. The equalities are removed with an orthonormal basis Z of
their null space (v = v0 + Z w), and the program is solved through its
multipliers y >= 0 on the inequality rows C = [V; T; cap]:

    minimize (C v0).y   subject to   (C Z)^T y = Z^T g,   y >= 0.

Only the right-hand side depends on the target, so one solver object is kept
and each target starts from the previous optimal basis. If the minimum of
g.v is nonnegative, the rows with positive multiplier name an identity, which
is then solved again over the rationals. Everything floating-point is only a
guess at which rows to use.

An earlier search eliminated the equalities with integer vectors, which left
numbers too badly scaled for the solver at 27 inputs; the version before this
one solved the program above directly, which is kept as a fallback.
"""
from math import gcd
import os

os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix
from flint import fmpz_mat as Mat
from flint import nmod_mat

try:
    from scipy.optimize._highspy import _core as _hs
except Exception:                       # the private interface moved: use linprog
    _hs = None

from exact_lp import repair
from find_bounds import exact, independent, label
from split_bounds import System

PRIME = 2**61-1


def independent_rows(rows):
    """Indices of a maximal independent set of rows, chosen modulo a large prime.

    Much faster than exact elimination on rows with huge entries. If the
    prime happened to hide a dependence or an independence, the exact solve
    that follows would fail or have fewer rows to use; it could not go wrong.
    """
    if not rows:
        return []
    ncols = len(rows[0])
    t = nmod_mat(len(rows), ncols, [x % PRIME for r in rows for x in r], PRIME).transpose()
    red, rank = t.rref()
    pivots, j = [], 0
    for i in range(rank):
        while int(red[i, j]) == 0:
            j += 1
        pivots.append(j)
        j += 1
    return pivots


def equilibrate(a, rounds=30):
    """Row and column scales, powers of two, that bring the entries near one."""
    r = np.zeros(a.shape[0])
    c = np.zeros(a.shape[1])
    with np.errstate(divide='ignore'):
        logs = np.where(a != 0, np.log2(np.abs(a), where=a != 0, out=np.zeros_like(a)), -np.inf)
    for _ in range(rounds):
        m = (logs+r[:, None]+c[None, :]).max(1)
        r -= np.where(np.isfinite(m), np.round(m/2), 0)
        m = (logs+r[:, None]+c[None, :]).max(0)
        c -= np.where(np.isfinite(m), np.round(m/2), 0)
    return np.exp2(r), np.exp2(c)


class Reduced:
    """The multiplier program for one set of inequality rows, hot-started."""

    def __init__(self, am, ineq, unit):
        n = am.shape[1]
        eu = np.zeros((1, n))
        eu[0, unit] = 1.0
        abar = np.vstack([am, eu])
        _, sv, vt = np.linalg.svd(abar, full_matrices=True)
        rank = int((sv > 1e-10*sv[0]).sum())
        self.z = vt[rank:].T
        b = np.zeros(len(abar))
        b[-1] = 1.0
        self.v0 = np.linalg.lstsq(abar, b, rcond=None)[0]
        c = np.vstack([np.eye(n), ineq]) if len(ineq) else np.eye(n)
        self.a = (c @ self.z).T.copy()
        self.cost = c @ self.v0
        self.nrow, self.ncol = self.a.shape
        self.free = set()
        self.h = None
        if _hs is not None and self.nrow:
            lp = _hs.HighsLp()
            lp.num_col_, lp.num_row_ = self.ncol, self.nrow
            lp.col_cost_ = self.cost
            lp.col_lower_ = np.zeros(self.ncol)
            lp.col_upper_ = np.full(self.ncol, _hs.kHighsInf)
            lp.row_lower_ = np.zeros(self.nrow)
            lp.row_upper_ = np.zeros(self.nrow)
            m = csc_matrix(self.a)
            lp.a_matrix_.format_ = _hs.MatrixFormat.kColwise
            lp.a_matrix_.start_ = m.indptr
            lp.a_matrix_.index_ = m.indices
            lp.a_matrix_.value_ = m.data
            self.h = _hs._Highs()
            self.h.setOptionValue('output_flag', False)
            self.h.setOptionValue('primal_feasibility_tolerance', 1e-10)
            self.h.setOptionValue('dual_feasibility_tolerance', 1e-10)
            self.h.passModel(lp)

    def solve(self, g, banned=()):
        """(status, minimum of g.v, multipliers). banned: columns forced to zero,
        whose V multipliers are therefore free."""
        banned = set(banned)
        rhs = self.z.T @ g
        if self.nrow == 0:
            return 'ok', float(g @ self.v0), np.zeros(self.ncol)
        if self.h is None:
            bounds = [(None, None) if j in banned else (0, None) for j in range(self.ncol)]
            res = linprog(self.cost, A_eq=self.a, b_eq=rhs, bounds=bounds, method='highs-ds',
                          options={'primal_feasibility_tolerance': 1e-10,
                                   'dual_feasibility_tolerance': 1e-10})
            if res.status == 0:
                return 'ok', float(g @ self.v0 - res.fun), np.array(res.x)
            return {2: 'infeasible', 3: 'unbounded'}.get(res.status, 'failed'), None, None
        inf = _hs.kHighsInf
        for j in banned-self.free:
            self.h.changeColBounds(j, -inf, inf)
        for j in self.free-banned:
            self.h.changeColBounds(j, 0.0, inf)
        self.free = banned
        for i in range(self.nrow):
            self.h.changeRowBounds(i, float(rhs[i]), float(rhs[i]))
        self.h.run()
        status = self.h.modelStatusToString(self.h.getModelStatus())
        if status == 'Optimal':
            y = np.array(self.h.getSolution().col_value)
            return 'ok', float(g @ self.v0 - self.h.getInfo().objective_function_value), y
        # Start afresh next time: a failed run can leave a poor basis.
        self.h.clearSolver()
        if status == 'Infeasible':
            return 'infeasible', None, None
        if status == 'Unbounded':
            return 'unbounded', None, None
        return 'failed', None, None


class Prover:
    def __init__(self, n, marks, minimum=4, system=None, parent=None, keep=None):
        """parent, keep: build from another Prover by keeping only these columns."""
        self.n = n
        self.sys = s = system if system is not None else System(n, marks, minimum)
        if parent is None:
            ps = list(s.positions(4))
            a = [s.row(p, 4) for p in ps]
            self.eqs = [(label('M', ps[i]), a[i]) for i in independent_rows(a)]
            del a
            tnames = [label('T', p) for p in s.positions(2)]
            trows = [s.row(p, 2) for p in s.positions(2)]
        else:
            if [parent.sys.columns[j] for j in keep] != list(s.columns):
                raise ArithmeticError('kept columns do not match the system')
            sliced = [(name, [r[j] for j in keep]) for name, r in parent.eqs]
            self.eqs = [sliced[i] for i in independent_rows([r for _, r in sliced])]
            d = parent.sys.dim
            tnames = parent.names[d:]
            trows = [[r[j] for j in keep] for r in parent.rows[d:]]
        self.names = ['V'+str(i) for i in range(s.dim)]+tnames
        self.rows = [[int(i == j) for j in range(s.dim)] for i in range(s.dim)]+trows
        self.unit = s.unit.index(1)
        self.determined = len(self.eqs) == s.dim
        self.value = {}
        self.note = {}
        self.repairs = 0
        if self.determined:
            return
        am = np.array([r for _, r in self.eqs], float).reshape(len(self.eqs), s.dim)
        at = np.array(self.rows[s.dim:], float).reshape(len(self.rows)-s.dim, s.dim)
        self.rs, self.cs = equilibrate(np.vstack([am, at]))
        self.am = am*self.rs[:len(am), None]*self.cs[None, :]
        self.at = at*self.rs[len(am):, None]*self.cs[None, :]
        self._null = None
        self._models = {}

    def reduced(self, cap=None):
        """The hot-started multiplier program, one for each cap."""
        if cap not in self._models:
            ineq = self.at
            if cap is not None:
                limit = np.array(self._cap_row(cap), float)*self.cs
                limit /= max(abs(limit).max(), 1e-300)
                ineq = np.vstack([ineq, limit[None, :]])
            try:
                self._models[cap] = Reduced(self.am, ineq, self.unit)
            except np.linalg.LinAlgError:
                self._models[cap] = None
        return self._models[cap]

    def scaled(self, sign, k):
        g = np.array(self.sys.coefficient(sign, k), float)*self.cs
        return g/max(abs(g).max(), 1e-300)

    def _cap_row(self, cap):
        s = self.sys
        return [3*cap*u-v for u, v in zip(s.unit, s.a4)]

    def _float(self, goal, cap, method):
        s = self.sys
        g = np.array(goal, float)*self.cs
        g /= max(abs(g).max(), 1e-300)
        ub = -self.at
        if cap is not None:
            limit = np.array(self._cap_row(cap), float)*self.cs
            limit /= max(abs(limit).max(), 1e-300)
            ub = np.vstack([ub, -limit[None, :]])
        bounds = [(0, None)]*s.dim
        bounds[self.unit] = (1.0, 1.0)
        return linprog(g, A_eq=self.am if len(self.am) else None,
                       b_eq=np.zeros(len(self.am)) if len(self.am) else None,
                       A_ub=ub if len(ub) else None,
                       b_ub=np.zeros(len(ub)) if len(ub) else None, bounds=bounds, method=method,
                       options={'primal_feasibility_tolerance': 1e-10,
                                'dual_feasibility_tolerance': 1e-10})

    def _nullspace(self):
        if self._null is None:
            if self.eqs:
                b, d = Mat([r for _, r in self.eqs]).nullspace()
                ns = b.transpose().tolist()[:d]
                g = gcd(*(gcd(*v) for v in ns))
                self._null = Mat([[x//g for x in v] for v in ns]).transpose()
            else:
                d = self.sys.dim
                self._null = Mat([[int(i == j) for j in range(d)] for i in range(d)])
        return self._null

    def prove(self, sign, k, cap=None):
        """A proof [d, [name, multiplier], ...] or None."""
        s = self.sys
        key = (sign, k, cap)
        goal = s.coefficient(sign, k)
        if self.determined:
            return exact(goal, self.eqs, [], [], [])
        names, rows = self.names, self.rows
        if cap is not None:
            names = names+['C']
            rows = rows+[self._cap_row(cap)]
        model = self.reduced(cap)
        if model is not None:
            status, value, y = model.solve(self.scaled(sign, k))
            if status == 'ok':
                self.value[key] = value
                if value < -1e-4:
                    self.note[key] = 'negative minimum'
                    return None
                y[self.unit] = 0
                for tol in (1e-9, 1e-11, 1e-7, 1e-13):
                    support = [i for i, x in enumerate(y) if x > tol]
                    for extra in ([self.unit], []):
                        proof = exact(goal, self.eqs, names, rows, sorted(set(support+extra)))
                        if proof:
                            return proof
            self.note[key] = 'reduced program: '+status
        return self._direct(goal, key, cap, names, rows)

    def _direct(self, goal, key, cap, names, rows):
        """The scaled program solved directly, then exact pivots."""
        s = self.sys
        first = None
        for method in ('highs-ds', 'highs-ipm'):
            res = self._float(goal, cap, method)
            if res.status == 2:
                # No nonnegative solution at all: the layout cannot occur, and a
                # certificate exists for any target. Found by the exact method.
                self.note[key] = 'empty'
                break
            if not res.success:
                continue
            self.value[key] = float(res.fun)
            if res.fun < -1e-4:
                self.note[key] = 'negative minimum'
                return None
            dv = np.array(res.lower.marginals)
            dt = -np.array(res.ineqlin.marginals)
            dual = np.concatenate([dv, dt])
            dual[self.unit] = 0
            if first is None:
                first = (dual, np.array(res.x))
            for tol in (1e-9, 1e-11, 1e-7, 1e-13):
                support = [i for i, x in enumerate(dual) if x > tol]
                for extra in ([self.unit], []):
                    proof = exact(goal, self.eqs, names, rows, sorted(set(support+extra)))
                    if proof:
                        return proof
        # Exact pivots from the best floating-point guess.
        self.repairs += 1
        basis = self._nullspace()
        h = [[int(v) for v in row] for row in (Mat(rows)*basis).tolist()]
        y = [int(v) for v in (Mat([goal])*basis).tolist()[0]]
        if first is not None:
            dual, x = first
            slack = np.concatenate([x, np.zeros(len(rows)-len(x))])
            order = sorted(range(len(rows)), key=lambda i: (0, -dual[i]) if dual[i] > 1e-13
                           else (1, slack[i] if i < len(x) else 0))
        else:
            # The scaled program had no solution. Ask for the multipliers
            # directly, as the earlier search did.
            proj = np.array(h, float)
            yf = np.array(y, float)
            order = list(range(len(rows)))
            if np.any(yf):
                yf /= abs(yf).max()
                hf = proj/np.maximum(abs(proj).max(1), 1)[:, None]
                for peak in (1e5, 1.0, 1e7, 1e3):
                    for method in ('highs-ds', 'highs-ipm'):
                        res = linprog(np.ones(len(hf)), A_eq=hf.T, b_eq=yf*peak, method=method,
                                      options={'primal_feasibility_tolerance': 1e-9,
                                               'dual_feasibility_tolerance': 1e-9})
                        if not res.success:
                            continue
                        support = [i for i, x in enumerate(res.x) if x > 1e-11]
                        proof = exact(goal, self.eqs, names, rows, support)
                        if proof:
                            return proof
                        marg = res.lower.marginals
                        order = sorted(range(len(rows)), key=lambda i: (0, -res.x[i])
                                       if res.x[i] > 1e-13 else (1, marg[i]))
            else:
                return exact(goal, self.eqs, names, rows, [])
        weight = [max(1, max(abs(v) for v in row)) for row in h]
        status, data = repair(h, y, order, weight)
        self.note[key] = self.note.get(key, '')+' exact: '+status
        if status == 'feasible':
            proof = exact(goal, self.eqs, names, rows, sorted(data))
            if proof is None:
                raise ArithmeticError('repaired basis did not give an identity')
            return proof
        return None

    def failures(self, cap=None, first_only=False):
        bad = []
        for k in range(self.n//2, -1, -1):
            for sign in (-1, 1):
                if self.prove(sign, k, cap) is None:
                    bad.append((sign, k))
                    if first_only:
                        return bad
        return bad

    def certificate(self, cap=None):
        """Proofs in the order the replay expects: sign +1 then -1, k rising.

        The targets are tried in the order in which they usually fail, so a
        system without a certificate is rejected quickly.
        """
        found = {}
        for k in range(self.n//2, -1, -1):
            for sign in (-1, 1):
                proof = self.prove(sign, k, cap)
                if proof is None:
                    return None
                found[sign, k] = proof
        return [found[sign, k] for sign in (1, -1) for k in range(self.n//2+1)]
