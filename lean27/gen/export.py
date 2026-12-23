"""Write Lean data for the 27-input systems and certificates.

Usage: python3 -B gen/export.py <index> <out.lean>
Reads ../bound27/bounds27.jsonl.gz. Recomputes every system from its marks.
"""
import gzip, json, os, sys
from fractions import Fraction
from math import comb, lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent
B27 = HERE.parent.parent / 'bound27'
sys.path.insert(0, str(B27))
os.environ['A40_RECOMPUTE'] = '1'
from systems27 import system  # noqa: E402


def interp(N, sign, k):
    """alpha[r][e] (e = -N/2..N/2) and D with D*ell_r(d) = sum_e alpha[r][e] e^d for d = 0..N."""
    m = (N - 2) // 2
    pts = list(range(-(N // 2), N // 2 + 1))
    def ell(r, d):
        if d % 2:
            return 0
        j = d // 2 - r
        if j < 0 or j > k:
            return 0
        return (sign if r else 3) * (-1) ** j * 7 ** (m - j) * comb(m - j, k - j)
    out = []
    for r in (0, 1):
        # Solve V a = ell with V[d][e] = pts[e]^d.
        n = len(pts)
        A = [[Fraction(p) ** d for p in pts] + [Fraction(ell(r, d))] for d in range(n)]
        for c in range(n):
            piv = next(i for i in range(c, n) if A[i][c] != 0)
            A[c], A[piv] = A[piv], A[c]
            inv = 1 / A[c][c]
            A[c] = [x * inv for x in A[c]]
            for i in range(n):
                if i != c and A[i][c] != 0:
                    f = A[i][c]
                    A[i] = [x - f * y for x, y in zip(A[i], A[c])]
        out.append([A[i][n] for i in range(n)])
    D = 1
    for row in out:
        for x in row:
            D = lcm(D, x.denominator)
    return D, [[int(x * D) for x in row] for row in out]


def crude(parts, certs, N, capterms):
    """The bound checked by Check.boundsOK."""
    total = [sum(map(sum, counts)) for dims, keys, counts in parts]
    cnt = 1
    tb = 1
    for (dims, keys, counts), t in zip(parts, total):
        cnt *= t
        tb *= 3 * t * 6 ** sum(dims)
    out = 0
    ca = sum(abs(a) for _, a in capterms)
    for sign, k, d, M, T, C in certs:
        D, alpha = interp(N, sign, k)
        sa = sum(abs(x) for row in alpha for x in row)
        sm = sum(abs(r[1]) for r in M)
        st = sum(abs(r[1]) for r in T)
        out = max(out, d * sa * cnt * (N // 2) ** N + D * (sm * cnt * (4 ** N + 2 ** N) + st * tb + C * ca))
    return out


def lean_int(x):
    return f'({x})' if x < 0 else str(x)


def lean_list(xs, f=str):
    return '[' + ','.join(f(x) for x in xs) + ']'


def zig(x):
    return 2 * x if x >= 0 else -2 * x - 1


def rows_lean(rows, NP):
    fields = [p + NP * zig(m) for p, m in rows]
    w = max([f.bit_length() for f in fields] + [1])
    code = 0
    for f in reversed(fields):
        code = (code << w) | f
    return f'⟨{len(fields)}, {w}, {hex(code)}⟩'


def rows_json(rows, NP):
    fields = [p + NP * zig(m) for p, m in rows]
    w = max([f.bit_length() for f in fields] + [1])
    # binary splitting, so that packing stays fast for many rows
    def pack(lo, hi):
        if hi - lo == 1:
            return fields[lo]
        mid = (lo + hi) // 2
        return pack(lo, mid) | (pack(mid, hi) << (w * (mid - lo)))
    code = pack(0, len(fields)) if fields else 0
    return [len(fields), w, format(code, 'x')]


def tree_json(rows, part_np):
    """Group rows (flat position, mult) by part positions, last part outermost."""
    P = len(part_np)
    def digits(f):
        out = []
        for n in part_np:
            out.append(f % n)
            f //= n
        return out
    items = sorted((digits(f)[::-1], m) for f, m in rows)  # last part first
    def build(items, level):
        if level == 0:
            return [0, [[d[-1], m] for d, m in items]]
        groups = []
        for d, m in items:
            if groups and groups[-1][0] == d[0]:
                groups[-1][1].append((d[1:], m))
            else:
                groups.append((d[0], [(d[1:], m)]))
        return [1, [[j, build(g, level - 1)] for j, g in groups]]
    return build(items, P - 1)


def load(i):
    with gzip.open(B27 / 'bounds27.jsonl.gz', 'rt') as f:
        for j, line in enumerate(f):
            if j == i:
                return json.loads(line)


def export(i, path):
    marks, minimum, cap, exclude, proofs = load(i)
    s = system(27, marks, minimum, exclude)
    N = s.N
    parts = []
    for dims, cs in s.parts:
        keys = sorted({tuple(u) for c in cs for u, v in c.items() if v})
        counts = [[c.get(u, 0) for c in cs] for u in keys]
        parts.append((list(dims), [list(u) for u in keys], counts))
    ntypes = [len(cs) for _, cs in s.parts]
    def grid(c):
        g, st = 0, 1
        for t, n in zip(c, ntypes):
            g += t * st
            st *= n
        return g
    sizes = list(s.sizes)
    NP = 1
    for n in sizes:
        NP *= n + 1
    def flat(name):
        idx = list(map(int, name[1:].split(',')))
        assert len(idx) == len(sizes) and all(0 <= j <= n for j, n in zip(idx, sizes))
        f, st = 0, 1
        for j, n in zip(idx, sizes):
            f += j * st
            st *= n + 1
        return f
    certs = []
    m = (N - 2) // 2
    for n_, proof in enumerate(proofs):
        sign = 1 if n_ <= m else -1
        k = n_ if n_ <= m else n_ - m - 1
        d = proof[0]
        M, T, C = [], [], 0
        for name, mult in proof[1:]:
            if name[0] == 'M':
                M.append((flat(name), mult))
            elif name[0] == 'T':
                T.append((flat(name), mult))
            elif name == 'C':
                C = mult
            else:
                assert name[0] == 'V'
        certs.append((sign, k, d, M, T, C))
    capterms = []
    if cap is not None:
        for c, u, a in zip(s.columns, s.unit, s.a4):
            if u:
                capterms.append((grid(c), 3 * cap))
            if a:
                capterms.append((grid(c), -1))
    part_np = []
    for dims, _ in s.parts:
        q = 1
        for n in dims:
            q *= n + 1
        part_np.append(q)
    if str(path).endswith('.json'):
        obj = {'N': N, 'bits': crude(parts, certs, N, capterms).bit_length() + 2,
               'parts': [[d, ks, cs] for d, ks, cs in parts],
               'cols': sorted(grid(c) for c in s.columns),
               'capTerms': [list(x) for x in capterms],
               'certs': [[1 if sg == 1 else 0, k, d, C, tree_json(M, part_np), tree_json(T, part_np)]
                         for sg, k, d, M, T, C in certs],
               'source': {'index': i, 'marks': marks, 'minimum': minimum, 'cap': cap, 'exclude': exclude}}
        Path(path).write_text(json.dumps(obj, separators=(',', ':')))
        return
    lines = []
    w = lines.append
    w('import Bound27.Check')
    w('namespace Bound27.Check')
    w(f'-- system {i}: {marks} minimum {minimum} cap {cap} exclude {exclude}')
    w('set_option maxRecDepth 100000 in')
    w(f'def sys{i} : Sys where')
    w(f'  N := {N}')
    w(f'  bits := {crude(parts, certs, N, capterms).bit_length() + 2}')
    w('  parts := [' + ',\n    '.join(
        f'⟨{lean_list(d)}, {lean_list(ks, lean_list)}, {lean_list(cs, lean_list)}⟩'
        for d, ks, cs in parts) + ']')
    w('  cols := ' + lean_list(sorted(grid(c) for c in s.columns)))
    w('  capTerms := ' + lean_list(capterms, lambda x: f'({x[0]},{lean_int(x[1])})'))
    for n_, (sign, k, d, M, T, C) in enumerate(certs):
        w(f'def cert{i}_{n_} : Cert := ⟨{"true" if sign == 1 else "false"}, {k}, {d}, {C},')
        w(f'  {rows_lean(M, NP)},')
        w(f'  {rows_lean(T, NP)}⟩')
    w(f'def certs{i} : List Cert := ' + lean_list([f'cert{i}_{n_}' for n_ in range(len(certs))]))
    w('end Bound27.Check')
    Path(path).write_text('\n'.join(lines) + '\n')


def export_itab(N, path):
    m = (N - 2) // 2
    lines = ['import Bound27.Check', 'namespace Bound27.Check',
             f'/-- Interpolation constants for length {N}. -/', f'def itab{N} : ITab := [']
    ents = []
    for sign in (1, -1):
        for k in range(m + 1):
            D, alpha = interp(N, sign, k)
            ents.append(f'  ({"true" if sign == 1 else "false"}, {k}, {D}, '
                        + lean_list(alpha, lambda row: lean_list(row, lean_int)) + ')')
    lines.append(',\n'.join(ents) + ']')
    lines.append('end Bound27.Check')
    Path(path).write_text('\n'.join(lines) + '\n')


if __name__ == '__main__':
    if sys.argv[1] == 'itab':
        export_itab(int(sys.argv[2]), sys.argv[3])
    else:
        export(int(sys.argv[1]), sys.argv[2])
