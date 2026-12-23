"""Independent replay. Shares with the project only: local() (coset profile lists, brute-force checked
separately), the plan list, and the column ORDER produced by refine.system (needed to interpret V<i>).
Everything else is recomputed: column filter, exclusions, expansions, Krawtchouk numbers (closed form),
M/T/C rows, and the target, which is verified as a POLYNOMIAL identity
    7^m (3A(t) + s B(t)) = sum_k (LHS_k / d_k) x^k (1-x)^(m-k),   x = 7 t^2,
column by column, with LHS_k = sum_i lambda_i R_i and exact rationals."""
import gzip, json, sys, time
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb
from split_bounds import local
import refine

N, m = 26, 12

@lru_cache(None)
def K(q, n, j, w):
    return sum((-1)**a * (q-1)**(j-a) * comb(w, a) * comb(n-w, j-a) for a in range(0, j+1))

def build(marks, minimum, exclude):
    parts = [local(name, int(i == 0)) for i, name in enumerate(marks)]
    rest = N - sum(sum(p[0]) for p in parts)
    parts.append(((rest,), [{(j,): 1} for j in range(rest+1)]))
    sizes = sum((p[0] for p in parts), ())
    cols = {}
    for ids in product(*(range(len(cs)) for _, cs in parts)):
        col = Counter()
        for factors in product(*(cs[i].items() for (_, cs), i in zip(parts, ids))):
            w = sum((k for k, _ in factors), ())
            mult = 1
            for _, v in factors: mult *= v
            col[w] += mult
        mn = min(sum(w) for w in col)
        if mn % 2: continue
        marked_zero = all(any(sum(k) == 0 for k in cs[i]) for (_, cs), i in zip(parts[:-1], ids[:-1]))
        if minimum == 6 and mn in (2, 4): continue
        if minimum == 4 and (mn == 2 or (mn == 4 and not marked_zero)): continue
        if exclude:
            bad = False
            for w in col:
                if w[0] == 1 and sum(w) == 6:
                    if exclude == 'no6' or (exclude == 'unpaired' and w[1] == 1) or (exclude == 'avoid' and w[2] > 0):
                        bad = True
            if bad: continue
        cols[ids] = (col, marked_zero, ids[-1])
    return sizes, cols

def row(kind, pos, sizes, colvals):
    out = []
    for col, _, _ in colvals:
        v = 0
        for w, mult in col.items():
            t = mult
            for n, j, x in zip(sizes, pos, w):
                t *= K(4 if kind == 'M' else 2, n, j, x)
                if not t: break
            if kind == 'M':
                if w == pos: t -= 2**N * mult
            else:
                h = sum(w)
                assert h % 2 == 0
                t *= (-1)**(h//2) * 3**((N-h)//2)
            v += t
        out.append(v)
    return out

# x^k (1-x)^(m-k) expanded in monomials
BERN = [[(-1)**(i-k) * comb(m-k, i-k) if i >= k else 0 for i in range(m+1)] for k in range(m+1)]

def main(sel):
    rows = [json.loads(l) for l in gzip.open('bounds25.jsonl.gz', 'rt')]
    plans = list(refine.plans())
    tot = 0
    for idx in sel:
        marks, minimum, cap, exclude = plans[idx]
        t0 = time.time()
        sizes, cols = build(marks, minimum, exclude)
        order = refine.system(marks, minimum, exclude).columns     # only the labelling of V<i>
        assert len(order) == len(set(order)) == len(cols) and set(order) == set(cols)
        colvals = [cols[ids] for ids in order]
        dim = len(colvals)
        cache = {}
        def get(name):
            if name not in cache:
                if name == 'C':
                    assert cap is not None
                    cache[name] = [3*cap*int(all(i == 0 for i in ids)) - int(mz and rw == 4 and not all(i == 0 for i in ids))
                                   for ids, (c, mz, rw) in zip(order, colvals)]
                elif name[0] == 'V':
                    i = int(name[1:]); assert 0 <= i < dim
                    cache[name] = [int(i == j) for j in range(dim)]
                else:
                    assert name[0] in 'MT'
                    pos = tuple(int(x) for x in name[1:].split(','))
                    assert len(pos) == len(sizes) and all(0 <= j <= n for j, n in zip(pos, sizes))
                    cache[name] = row(name[0], pos, sizes, colvals)
            return cache[name]
        proofs = rows[idx][4]
        assert len(proofs) == 2*(m+1)
        for si, s in enumerate((1, -1)):
            # sum_k LHS_k/d_k * Bernstein_k  as monomial coefficients, per column
            acc = [[Fraction(0)]*(m+1) for _ in range(dim)]
            for k in range(m+1):
                pr = proofs[si*(m+1)+k]
                d = pr[0]; assert type(d) is int and d > 0
                lhs = [0]*dim
                for name, mult in pr[1:]:
                    assert type(mult) is int and (name[0] == 'M' or mult > 0)
                    r = get(name)
                    lhs = [a + mult*b for a, b in zip(lhs, r)]
                for c in range(dim):
                    if lhs[c]:
                        f = Fraction(lhs[c], d)
                        for i in range(k, m+1):
                            acc[c][i] += f*BERN[k][i]
            for c, (col, _, _) in enumerate(colvals):
                want = [0]*(m+2)
                for w, mult in col.items():
                    h = sum(w)
                    if w[0] == 0:
                        j = h//2; want[j] += 3*mult*(-1)**j * 7**(m-j) if j <= m else 0
                        assert j <= m
                    else:
                        j = (h-2)//2; assert 0 <= j <= m
                        want[j] += s*mult*(-1)**j * 7**(m-j)
                assert acc[c] == [Fraction(x) for x in want[:m+1]], ('POLYNOMIAL IDENTITY FAILS', idx, marks, s, c)
            tot += m+1
        print(f'{idx:3d} {marks} min={minimum} cap={cap} excl={exclude!r} dim={dim} rows={len(cache)} ok  {time.time()-t0:.1f}s', flush=True)
    print('independently verified proofs:', tot)

if __name__ == '__main__':
    sel = [int(a) for a in sys.argv[1:]] or list(range(139))
    main(sel)
