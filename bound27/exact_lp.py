"""Exact repair of a floating-point LP answer.

The certificate search asks for multipliers lam >= 0 with

    sum_i lam_i * H[i] = y        (H has N integer rows of length k)

A floating-point solver returns a basis that is feasible only up to its
tolerance. In badly scaled systems the exact solution on that basis can have a
slightly negative entry. Starting from the solver's basis, the dual simplex
method below pivots in exact rational arithmetic until the basis is feasible,
or until a row of the inverse basis proves that no solution exists.

Nothing here is trusted by the proof: a certificate found this way is replayed
with integers like every other one.
"""
from flint import fmpq, fmpq_mat, fmpz_mat


def _pivot_rows(rows):
    """Indices of rows that are independent of the earlier ones."""
    t, _, rank = fmpz_mat(rows).transpose().rref()
    out, j = [], 0
    for i in range(rank):
        while not t[i, j]:
            j += 1
        out.append(j)
        j += 1
    return out


def choose_basis(H, order, k):
    """The first k independent rows of H in the given order."""
    picked = _pivot_rows([H[i] for i in order])
    return [order[j] for j in picked][:k] if len(picked) >= k else None


def repair(H, y, order, cost, limit=400):
    """Return ('feasible', {row: multiplier}), ('infeasible', u) or ('unknown', None).

    order lists all rows, the solver's basic rows first. cost holds positive
    integers. For 'infeasible', u satisfies u.H[i] >= 0 for every i and
    u.y < 0, which no nonnegative combination can meet.
    """
    n, k = len(H), len(y)
    basis = choose_basis(H, order, k)
    if basis is None:
        return 'unknown', None
    Hq = fmpq_mat(fmpz_mat(H))
    yq = fmpq_mat(fmpz_mat([[v] for v in y]))
    c = [fmpq(int(v)) for v in cost]
    shifted = False
    for step in range(limit):
        M = fmpq_mat(fmpz_mat([H[i] for i in basis])).transpose()
        inv = M.inv()
        lam = inv*yq
        neg = [(lam[r, 0]*c[basis[r]], r) for r in range(k) if lam[r, 0] < 0]
        if not neg:
            return 'feasible', {basis[r]: lam[r, 0] for r in range(k) if lam[r, 0] > 0}
        # Most negative first; after many steps the smallest index, which cannot cycle.
        r = min(neg)[1] if step < 60 else min(neg, key=lambda t: basis[t[1]])[1]
        u = fmpq_mat(1, k, [inv[r, j] for j in range(k)])
        alpha = Hq*u.transpose()
        pi = fmpq_mat(1, k, [c[i] for i in basis])*inv
        hp = Hq*pi.transpose()
        inside = set(basis)
        best = None
        for j in range(n):
            if j in inside:
                continue
            d = c[j]-hp[j, 0]
            if d < 0:
                if shifted:
                    raise ArithmeticError('dual feasibility lost')
                c[j] -= d
                d = fmpq(0)
            a = alpha[j, 0]
            if a < 0:
                ratio = d/(-a)
                if best is None or ratio < best[0]:
                    best = (ratio, j)
        shifted = True
        if best is None:
            return 'infeasible', [inv[r, j] for j in range(k)]
        basis[r] = best[1]
    return 'unknown', None
