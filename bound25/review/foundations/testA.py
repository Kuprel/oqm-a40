"""Claim A: direct density-matrix simulation of M_3 codes versus t B(t) / (3 A(t)).

Nothing here uses the README's derivation except the final formula being compared.
The stabilizer group is built from the label code and the sign rule; invariance
under the actual unitary U^{(x)n} (U: X->Y->Z->X) is checked with matrices; the
output is computed from Pi rho Pi and from an explicit isometry onto the codespace.
"""
import sys, random, itertools
import numpy as np
import f4

I2 = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
Z = np.array([[1, 0], [0, -1]], dtype=complex)
PA = [I2, X, Y, Z]                      # labels 0,1,w,w^2 -> I,X,Y,Z

# M_3: rotation by 2pi/3 about (1,1,1)
U = (I2 - 1j * (X + Y + Z)) / 2
assert np.allclose(U @ U.conj().T, I2)
cyc = [np.allclose(U @ X @ U.conj().T, Y), np.allclose(U @ Y @ U.conj().T, Z),
       np.allclose(U @ Z @ U.conj().T, X)]
if not all(cyc):
    U = U.conj().T
    cyc = [np.allclose(U @ X @ U.conj().T, Y), np.allclose(U @ Y @ U.conj().T, Z),
           np.allclose(U @ Z @ U.conj().T, X)]
assert all(cyc), 'U does not realise X->Y->Z->X'

# single-qubit phase table, derived from the matrices: s_a s_b = i^PH[a][b] s_{a+b}
PH = [[None] * 4 for _ in range(4)]
for a in range(4):
    for b in range(4):
        prod = PA[a] @ PA[b]
        for e in range(4):
            if np.allclose(prod, (1j ** e) * PA[a ^ b]):
                PH[a][b] = e
assert all(PH[a][b] is not None for a in range(4) for b in range(4))


def kron_all(ms):
    out = np.array([[1]], dtype=complex)
    for m in ms:
        out = np.kron(out, m)
    return out


def pauli(x):
    return kron_all([PA[a] for a in x])


def span(basis, n):
    words = [(0,) * n]
    for b in basis:
        words = [f4.add(w, f4.smul(c, b)) for w in words for c in range(4)]
    return words


def check_group_law(words):
    """g(x) g(y) = g(x+y) with g(x) = (-1)^{wt/2} P(x), by exact phase arithmetic."""
    bad = 0
    for x in words:
        for y in words:
            e = sum(PH[a][b] for a, b in zip(x, y)) % 4      # P(x)P(y) = i^e P(x+y)
            lhs = (f4.wt(x) + f4.wt(y) + e) % 4                # i^{wt} = (-1)^{wt/2}
            rhs = f4.wt(f4.add(x, y)) % 4
            if lhs != rhs:
                bad += 1
    return bad


def run_code(name, Cbasis, n, ts, rng, report):
    m = len(Cbasis)
    assert 2 * m + 1 == n and f4.is_self_orthogonal(Cbasis)
    Cw = span(Cbasis, n)
    assert len(set(Cw)) == 4 ** m
    assert all(f4.wt(x) % 2 == 0 for x in Cw)
    dim = 2 ** n
    # signed stabilizer group and projector
    Pi = np.zeros((dim, dim), dtype=complex)
    for x in Cw:
        Pi += (-1) ** (f4.wt(x) // 2) * pauli(x)
    Pi /= len(Cw)
    ok_proj = np.allclose(Pi @ Pi, Pi) and np.allclose(Pi, Pi.conj().T)
    rk = int(round(np.trace(Pi).real))
    Un = kron_all([U] * n)
    ok_inv = np.allclose(Un @ Pi @ Un.conj().T, Pi)
    # sign rule is forced: flipping the sign of one generator's coset breaks invariance
    # (elements whose expansion in the F_2-basis {b, w b} has odd coefficient on b_0)
    b0 = Cbasis[0]
    rest = span(Cbasis[1:], n)
    Pi2 = np.zeros((dim, dim), dtype=complex)
    for r in rest:
        for c in range(4):
            x = f4.add(r, f4.smul(c, b0))
            flip = -1 if c in (1, 3) else 1          # character: coefficient of '1' in c = c0 + c1 w
            Pi2 += flip * (-1) ** (f4.wt(x) // 2) * pauli(x)
    Pi2 /= len(Cw)
    ok_alt_is_proj = np.allclose(Pi2 @ Pi2, Pi2)
    alt_inv = np.allclose(Un @ Pi2 @ Un.conj().T, Pi2)
    # group law on C by exact phases
    bad_c = check_group_law(Cw)
    # extension D with root coordinate first
    dual = f4.hdual(Cbasis, n)
    v = next(d for d in dual if not f4.in_span(Cbasis, d, n))
    # make sure v is a logical class: norm must be one
    norm_v = f4.herm(v, v)
    Dbasis = [(0,) + b for b in Cbasis] + [(1,) + v]
    N = n + 1
    sd = f4.is_self_orthogonal(Dbasis) and f4.rank(Dbasis, N) == N // 2
    Dw = span(Dbasis, N)
    bad_d = check_group_law(Dw) if len(Dw) <= 1024 else check_group_law(rng.sample(Dw, 600))
    A = [0] * (m + 1)
    B = [0] * (m + 1)
    for x in Dw:
        w = f4.wt(x)
        if x[0] == 0:
            A[w // 2] += 1
        else:
            B[(w - 2) // 2] += 1
    # logical Paulis, unsigned, straight from the three nonzero cosets
    Ls = [pauli(f4.smul(c, v)) for c in (1, 2, 3)]
    # isometry onto the codespace
    evals, evecs = np.linalg.eigh(Pi)
    V = evecs[:, evals > 0.5]
    assert V.shape[1] == rk
    ls = [V.conj().T @ L @ V for L in Ls]
    ok_logical = all(np.allclose(l @ l, np.eye(2)) for l in ls) and \
        all(np.allclose(ls[i] @ ls[j] + ls[j] @ ls[i], 0) for i in range(3) for j in range(i))
    maxerr = 0.0
    maxperr = 0.0
    maxspread = 0.0
    for t in ts:
        rho1 = (I2 + t * (X + Y + Z)) / 2
        rho = kron_all([rho1] * n)
        sig = Pi @ rho @ Pi
        p = np.trace(sig).real
        At = sum(A[j] * (-t * t) ** j for j in range(m + 1))
        Bt = sum(B[j] * (-t * t) ** j for j in range(m + 1))
        maxperr = max(maxperr, abs(p - At / 4 ** m))
        if p < 1e-9:
            continue
        coords = [np.trace(L @ sig).real / p for L in Ls]
        rhoL = V.conj().T @ rho @ V
        rhoL = rhoL / np.trace(rhoL).real
        coords2 = [np.trace(l @ rhoL).real for l in ls]
        bloch_len = np.sqrt(max(0.0, 2 * np.trace(rhoL @ rhoL).real - 1))
        pred = abs(t * Bt / (3 * At))
        for c in coords + coords2:
            maxerr = max(maxerr, abs(abs(c) - pred))
        maxspread = max(maxspread, abs(bloch_len - np.sqrt(3) * pred))
    report.append((name, n, ok_proj, rk, ok_inv, ok_alt_is_proj, alt_inv, bad_c, norm_v, sd, bad_d,
                   ok_logical, maxperr, maxerr, maxspread, A, B))


def main():
    rng = random.Random(20261222)
    ts = [0.05, 0.2, 7 ** -0.5, 0.45, 0.55, 3 ** -0.5, -0.3]
    report = []
    # five-qubit code from its textbook generators XZZXI, IXZZX, XIXZZ, ZXIXZ
    g = [(1, 3, 3, 1, 0), (0, 1, 3, 3, 1), (1, 0, 1, 3, 3), (3, 1, 0, 1, 3)]
    b5, _ = f4.rref(g, 5)
    assert len(b5) == 2, 'five-qubit labels are not an F_4-linear [5,2] code'
    # all 16 additive combinations lie in the F_4 span
    assert all(f4.in_span(b5, x, 5) for x in g)
    run_code('five-qubit', list(b5), 5, ts, rng, report)
    # Steane code: X- and Z-type Hamming checks -> F_4 (x) simplex
    H = [(0, 0, 0, 1, 1, 1, 1), (0, 1, 1, 0, 0, 1, 1), (1, 0, 1, 0, 1, 0, 1)]
    run_code('Steane', H, 7, ts, rng, report)
    # random codes: shorten a random self-dual code at coordinate 0
    for n, count in ((5, 4), (7, 8), (9, 6)):
        for i in range(count):
            D = f4.random_self_dual(n + 1, rng)
            R, piv = f4.rref(D, n + 1)
            # words with zero first coordinate: rows not pivoting on column 0
            assert piv[0] == 0
            C = [r[1:] for r in R[1:]]
            run_code(f'random n={n} #{i}', C, n, ts, rng, report)
    hdr = ('name n proj rank U-inv altproj alt-inv badC norm(v) Dselfdual badD logicalPauli '
           'max|p-A/|C|| max||coord|-|tB/3A|| max|len-sqrt3*pred|')
    print(hdr)
    for r in report:
        print(*r[:12], f'{r[12]:.2e} {r[13]:.2e} {r[14]:.2e}', 'A=', r[15], 'B=', r[16])
    assert all(r[2] and r[3] == 2 and r[4] and r[7] == 0 and r[8] == 1 and r[9] and r[10] == 0
               and r[11] and r[12] < 1e-9 and r[13] < 1e-9 and r[14] < 1e-7 for r in report)
    assert all(r[5] and not r[6] for r in report), 'sign flip did not break invariance'
    print('ALL CLAIM-A CHECKS PASSED on', len(report), 'codes;', len(ts), 't values each')
    r5 = report[0]
    print('five-qubit A,B:', r5[15], r5[16], '(README: A=1+15t^4, B=-30t^2+18t^4)')


if __name__ == '__main__':
    main()
