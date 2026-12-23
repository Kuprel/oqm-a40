"""Claim A, second method: apply the signed stabilizer generators (I + g)/2 one at a time to the
dense input density matrix (index arithmetic, no Kronecker sums), then read the three logical
expectations.  Wider variety of codes than testA.py (planted blocks, weight-two words), n up to 11.
Also: exact check of g(x)g(y) = g(x+y) on random pairs for self-dual codes up to length 20."""
import sys, random
import numpy as np
import f4, gen


def pauli_masks(x, n):
    """x-mask (X or Y), z-mask (Y or Z), number of Y; site s is bit n-1-s."""
    xm = zm = ny = 0
    for s, a in enumerate(x):
        bit = 1 << (n - 1 - s)
        if a in (1, 2):
            xm |= bit
        if a in (2, 3):
            zm |= bit
        if a == 2:
            ny += 1
    return xm, zm, ny


PAR = None


def parity_table(n):
    idx = np.arange(1 << n, dtype=np.int64)
    par = np.zeros(1 << n, dtype=np.int64)
    for b in range(n):
        par ^= (idx >> b) & 1
    return idx, par


def apply_pauli(sigma, x, n, idx, par):
    """Return P(x) @ sigma."""
    xm, zm, ny = pauli_masks(x, n)
    src = idx ^ xm
    phase = (1j ** ny) * (1 - 2 * par[src & zm])
    return phase[:, None] * sigma[src, :]


def trace_pauli(sigma, x, n, idx, par):
    """Tr(P(x) sigma)."""
    xm, zm, ny = pauli_masks(x, n)
    src = idx ^ xm
    phase = (1j ** ny) * (1 - 2 * par[src & zm])
    return np.sum(phase * sigma[src, idx])


def self_test():
    """apply_pauli agrees with explicit Kronecker products on 3 qubits."""
    I2 = np.eye(2, dtype=complex)
    X = np.array([[0, 1], [1, 0]], dtype=complex)
    Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
    Z = np.array([[1, 0], [0, -1]], dtype=complex)
    PA = [I2, X, Y, Z]
    n = 3
    idx, par = parity_table(n)
    rng = np.random.default_rng(1)
    S = rng.normal(size=(8, 8)) + 1j * rng.normal(size=(8, 8))
    for x in [(1, 2, 3), (0, 2, 2), (3, 0, 1), (2, 2, 2), (1, 1, 0)]:
        M = np.kron(np.kron(PA[x[0]], PA[x[1]]), PA[x[2]])
        assert np.allclose(apply_pauli(S, x, n, idx, par), M @ S)
        assert np.allclose(trace_pauli(S, x, n, idx, par), np.trace(M @ S))


def run(name, D, n, ts, out):
    """D: self-dual basis of length n+1 with the root at coordinate 0."""
    N = n + 1
    m = n // 2
    R, piv = f4.rref(D, N)
    assert piv[0] == 0
    C = [r[1:] for r in R[1:]]
    assert len(C) == m and f4.is_self_orthogonal(C)
    v = R[0][1:]                         # (1, v) in D, so v is a logical class
    assert f4.herm(v, v) == 1 and all(f4.herm(c, v) == 0 for c in C)
    A = [0] * (m + 1)
    B = [0] * (m + 1)
    for lo, hi in f4.enum_masks(D):
        s = lo | hi
        w = s.bit_count()
        if s & 1:
            B[(w - 2) // 2] += 1
        else:
            A[w // 2] += 1
    idx, par = parity_table(n)
    gens = []
    for b in C:
        for x in (b, f4.smul(2, b)):
            gens.append(((-1) ** (f4.wt(x) // 2), x))
    logical = [f4.smul(c, v) for c in (1, 2, 3)]
    worst_p = worst_c = 0.0
    for t in ts:
        r1 = np.array([[1 + t, t - 1j * t], [t + 1j * t, 1 - t]], dtype=complex) / 2
        rho = np.array([[1]], dtype=complex)
        for _ in range(n):
            rho = np.kron(rho, r1)
        sigma = rho
        for sgn, x in gens:
            sigma = (sigma + sgn * apply_pauli(sigma, x, n, idx, par)) / 2
        p = np.trace(sigma).real
        At = sum(A[j] * (-t * t) ** j for j in range(m + 1))
        Bt = sum(B[j] * (-t * t) ** j for j in range(m + 1))
        worst_p = max(worst_p, abs(p - At / 4 ** m))
        coords = [trace_pauli(sigma, y, n, idx, par) / p for y in logical]
        assert all(abs(c.imag) < 1e-10 for c in coords)
        pred = abs(t * Bt / (3 * At))
        worst_c = max(worst_c, max(abs(abs(c.real) - pred) for c in coords))
    out.append((name, n, worst_p, worst_c, A, B))


def group_law_random(rng):
    """g(x)g(y) = g(x+y) on random pairs, exact phases, lengths 12..20."""
    PH = [[0, 0, 0, 0], [0, 0, 1, 3], [0, 3, 0, 1], [0, 1, 3, 0]]   # s_a s_b = i^PH s_{a+b}
    I2 = np.eye(2, dtype=complex)
    PA = [I2, np.array([[0, 1], [1, 0]], dtype=complex), np.array([[0, -1j], [1j, 0]], dtype=complex),
          np.array([[1, 0], [0, -1]], dtype=complex)]
    for a in range(4):
        for b in range(4):
            assert np.allclose(PA[a] @ PA[b], (1j ** PH[a][b]) * PA[a ^ b])
    pairs = bad = codes = 0
    for N in (12, 14, 16, 18, 20):
        for _ in range(40):
            D = f4.random_self_dual(N, rng)
            codes += 1
            for _ in range(500):
                x, y = f4.rand_comb(D, rng), f4.rand_comb(D, rng)
                e = sum(PH[a][b] for a, b in zip(x, y)) % 4
                if (f4.wt(x) + f4.wt(y) + e - f4.wt(f4.add(x, y))) % 4:
                    bad += 1
                pairs += 1
    return codes, pairs, bad


def main():
    rng = random.Random(int(sys.argv[1]))
    self_test()
    ts = [0.1, 7 ** -0.5, 0.33, 0.5, -0.25]
    out = []
    plans = [(7, ['e7']), (7, ['d8']), (7, ['d4', 'd4']), (7, ['e5']), (7, []), (7, []),
             (9, ['d10']), (9, ['e5', 'e5']), (9, ['d6', 'd4']), (9, ['e7']), (9, ['d4']), (9, []), (9, []),
             (11, ['e5', 'e7']), (11, ['d6', 'd6']), (11, ['d4', 'd4', 'd4']), (11, [])]
    for n, kinds in plans:
        D = gen.planted(n + 1, rng, kinds)
        run(f'planted {kinds}', D, n, ts, out)
    print('name | n | max|p - A/|C|| | max||coord| - |tB/3A||| | A | B')
    for r in out:
        print(f'{r[0]:28s} {r[1]:2d} {r[2]:.2e} {r[3]:.2e} A={r[4]} B={r[5]}')
    assert all(r[2] < 1e-10 and r[3] < 1e-9 for r in out)
    print('distinct (A,B) pairs:', len({(tuple(r[4]), tuple(r[5])) for r in out}), 'of', len(out), 'codes')
    print('CLAIM A (generator method) PASSED on', len(out), 'codes,', len(ts), 't values each')
    codes, pairs, bad = group_law_random(rng)
    print(f'group law g(x)g(y)=g(x+y): {codes} codes, {pairs} random pairs, violations: {bad}')


if __name__ == '__main__':
    main()
