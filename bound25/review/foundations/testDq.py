"""Claim D(ii), quantum side: for self-dual D of length 6 and 8 build the signed projector as a
matrix, check it is a rank-one projector, and compare <eps|Pi|eps> on every product of T-type
eigenstates with 2^-N sum_x (-1)^{wt/2} 3^{-wt/2} prod_{s in supp x} eps_s, and the group sums
with the README's Krawtchouk expression."""
import sys, random
from itertools import product
import numpy as np
import f4, gen
from testD import split_enum, tables, eval_T, random_partition

I2 = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
Z = np.array([[1, 0], [0, -1]], dtype=complex)
PA = [I2, X, Y, Z]


def kron_all(ms):
    out = np.array([[1]], dtype=complex)
    for m in ms:
        out = np.kron(out, m)
    return out


def main():
    rng = random.Random(int(sys.argv[1]))
    # eigenvectors of (X+Y+Z)/sqrt3: column 0 eigenvalue +1, column 1 eigenvalue -1
    ev, W = np.linalg.eigh((X + Y + Z) / np.sqrt(3))
    W = W[:, ::-1]
    assert np.allclose(ev[::-1], [1, -1])
    worst = 0.0
    n_codes = 0
    for N, count in ((6, 6), (8, 8)):
        for it in range(count):
            basis = f4.random_self_dual(N, rng) if it % 2 else gen.seeded(N, rng, rng.randrange(1, N // 2 + 1))
            words = [(0,) * N]
            for b in basis:
                words = [f4.add(w, f4.smul(c, b)) for w in words for c in range(4)]
            dim = 2 ** N
            Pi = np.zeros((dim, dim), dtype=complex)
            for x in words:
                Pi += (-1) ** (f4.wt(x) // 2) * kron_all([PA[a] for a in x])
            Pi /= dim
            assert np.allclose(Pi @ Pi, Pi) and abs(np.trace(Pi).real - 1) < 1e-9
            assert np.linalg.eigvalsh(Pi).min() > -1e-9
            WN = kron_all([W] * N)
            diag = np.real(np.diag(WN.conj().T @ Pi @ WN))      # index bits: 0 -> +, 1 -> -
            assert diag.min() > -1e-12 and abs(diag.sum() - 1) < 1e-9
            # per-pattern formula
            for idx in range(dim):
                eps = [1 - 2 * ((idx >> (N - 1 - s)) & 1) for s in range(N)]
                val = 0.0
                for x in words:
                    w = f4.wt(x)
                    pr = 1
                    for s in range(N):
                        if x[s]:
                            pr *= eps[s]
                    val += (-1) ** (w // 2) * 3 ** (-w / 2) * pr
                val /= dim
                worst = max(worst, abs(val - diag[idx]))
            # grouped sums against the README expression
            for _ in range(3):
                masks = random_partition(N, rng)
                sizes = [m.bit_count() for m in masks]
                F = split_enum(basis, masks)
                K2 = tables(2, sizes)
                for j in product(*(range(n + 1) for n in sizes)):
                    direct = 0.0
                    for idx in range(dim):
                        neg = [sum(((idx >> (N - 1 - s)) & 1) for s in range(N) if m >> s & 1) for m in masks]
                        if tuple(neg) == j:
                            direct += diag[idx]
                    formula = eval_T(F, sizes, N, j, K2) / (2 ** N * 3 ** (N // 2))
                    worst = max(worst, abs(direct - formula))
            n_codes += 1
    print('codes:', n_codes, ' max |matrix - formula| =', worst)
    assert worst < 1e-9
    print('CLAIM D(ii) QUANTUM CHECK PASSED')


if __name__ == '__main__':
    main()
