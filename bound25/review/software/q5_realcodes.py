"""Evaluate the checker's rows and targets on actual Hermitian self-dual codes of small length,
with my own F4 arithmetic, my own generator matrices (typed from the prose), my own coset counting.
 (1) every split MacWilliams row M must vanish on the true coset counts,
 (2) every T row must be >= 0,
 (3) the target L_{s,k} built as in check_system must equal the Bernstein coefficient computed
     directly from the code's (A_j, B_j),
 (4) the signed operators g(x) = (-1)^{wt/2} P(x) multiply like a group (premise of the T rows),
 (5) when the code happens to satisfy a system's hypotheses, every coset that occurs must be one of the
     columns the filtered system keeps (minimum 4 / minimum 6 / no6 / unpaired / avoid)."""
import random, sys, time
from collections import Counter
from itertools import product
from math import comb
from split_bounds import System
from check_bounds import expand, read_row

W, W2 = 2, 3
LOG = {1: 0, 2: 1, 3: 2}; EXP = [1, 2, 3]
def mul(a, b): return 0 if a == 0 or b == 0 else EXP[(LOG[a]+LOG[b]) % 3]
def inv(a): return EXP[(-LOG[a]) % 3]
def conj(a): return mul(a, a)
def add(x, y): return tuple(a ^ b for a, b in zip(x, y))
def smul(c, x): return tuple(mul(c, a) for a in x)
def herm(x, y):
    s = 0
    for a, b in zip(x, y): s ^= mul(conj(a), b)
    return s
def span(rows, n):
    out = [(0,)*n]
    for r in rows: out = [add(t, smul(c, r)) for t in out for c in range(4)]
    return out
def rref(rows):
    rows = [list(r) for r in rows]; piv = []; r = 0
    n = len(rows[0]) if rows else 0
    for c in range(n):
        p = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if p is None: continue
        rows[r], rows[p] = rows[p], rows[r]
        iv = inv(rows[r][c]); rows[r] = [mul(iv, a) for a in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                f = rows[i][c]; rows[i] = [a ^ mul(f, b) for a, b in zip(rows[i], rows[r])]
        piv.append(c); r += 1
    return rows[:r], piv
def nullspace_of_conj(gens, n):
    """basis of {v : <g, v> = 0 for all g}"""
    if not gens: return [tuple(int(i == j) for j in range(n)) for i in range(n)]
    R, piv = rref([[conj(a) for a in g] for g in gens])
    free = [c for c in range(n) if c not in piv]
    basis = []
    for f in free:
        v = [0]*n; v[f] = 1
        for row, p in zip(R, piv): v[p] = row[f]      # char 2: minus = plus
        basis.append(tuple(v))
    return basis
def rank(rows): return len(rref(rows)[0]) if rows else 0

def local_rows(name):
    k = name[0]
    if name == 's1': return 1, (1, 0), []
    if name == 'p10': return 10, (1, 1, 8), [(1,1,1,1,1,1,0,0,0,0), (1,1,0,0,0,0,1,1,1,1)]
    if k == 'c':
        blocks, hits = name[1:].split('_')
        blocks = [int(b) for b in blocks]; hits = [int(h) for h in hits]
        reps = {(4,2): (1,1,0,0), (4,3): (1,W,W2,0), (6,2): (1,1,0,0,0,0), (6,3): (0,1,0,1,0,1), (6,4): (W,W2,0,1,0,1)}
        extra = 5 - sum(hits)
        x = (1,) + sum((reps[b, h] for b, h in zip(blocks, hits)), ()) + (1,)*extra
        n = len(x); rows = [x]; start = 1
        for b in blocks:
            for j in range(1, b//2):
                r = [0]*n; r[start] = r[start+1] = r[start+2*j] = r[start+2*j+1] = 1; rows.append(tuple(r))
            start += b
        return n, (1,) + tuple(blocks) + (extra,), rows
    size = int(name[1:])
    if k == 'w': return size, None, [(1,)*size]
    if k == 'd':
        rows = []
        for j in range(1, size//2):
            r = [0]*size; r[0] = r[1] = r[2*j] = r[2*j+1] = 1; rows.append(tuple(r))
        return size, None, rows
    if name == 'e5': return 5, None, [(1,1,1,1,0), (0,1,W,W2,1)]
    if name == 'e7': return 7, None, [tuple((x >> j) & 1 for x in range(1, 8)) for j in range(3)]
    if k in 'ruv':
        unit = {'r': 'd4', 'u': 'd6', 'v': 'e5'}[k]
        us, _, ur = local_rows(unit); rows = []
        for b in range(size//us):
            for r in ur: rows.append((0,)*(us*b) + r + (0,)*(size-us*(b+1)))
        return size, None, rows
    raise ValueError(name)

def make_code(marks, N, rng):
    gens = []; info = []; start = 0
    for i, name in enumerate(marks):
        size, dims, rows = local_rows(name)
        if dims is None: dims = (1, size-1) if i == 0 else (size,)
        if i > 0 and name == 's1': raise ValueError
        info.append((start, size, dims, rows))
        gens += [(0,)*start + r + (0,)*(N-start-size) for r in rows]
        start += size
    assert start <= N
    for g in gens:
        for h in gens: assert herm(g, h) == 0
    assert rank(gens) == len(gens)
    while len(gens) < N//2:
        basis = nullspace_of_conj(gens, N)
        v = (0,)*N
        for b in basis: v = add(v, smul(rng.randrange(4), b))
        if sum(a != 0 for a in v) % 2: continue
        if rank(gens + [v]) == len(gens): continue
        gens.append(v)
    for g in gens:
        for h in gens: assert herm(g, h) == 0
    return gens, info, start

def group_weights(vec, dims):
    out = []; a = 0
    for d in dims:
        out.append(sum(1 for t in vec[a:a+d] if t)); a += d
    return tuple(out)

PHASE = {(1,2): 1, (2,3): 1, (3,1): 1, (2,1): 3, (3,2): 3, (1,3): 3}   # exponent of i:  XY = iZ etc.
def sign_ok(x, y):
    e = sum(PHASE.get((a, b), 0) for a, b in zip(x, y))                 # P(x)P(y) = i^e P(x+y)
    wx = sum(a != 0 for a in x); wy = sum(a != 0 for a in y); wz = sum(a != b for a, b in zip(x, y))
    return (e + wx + wy - wz) % 4 == 0                                  # (-1)^{wt/2} = i^{wt}

def test(marks, N, rng, stats, checks):
    n = N-1; m = n//2
    gens, info, used = make_code(marks, N, rng)
    D = span(gens, N)
    assert len(set(D)) == 4**(N//2)
    s = System(n, marks, 0)                        # minimum 0: only odd-parity columns are dropped
    col_index = {ids: j for j, ids in enumerate(s.columns)}
    caches = [dict() for _ in info]
    spans = [span(rows, size) for (_, size, _, rows) in info]
    def local_id(p, r):
        c = caches[p]
        if r not in c:
            dims = info[p][2]
            prof = Counter(group_weights(add(r, u), dims) for u in spans[p])
            hits = [i for i, col in enumerate(s.parts[p][1]) if dict(col) == dict(prof)]
            assert len(hits) == 1, ('local profile not found / ambiguous', marks, p, prof)
            c[r] = hits[0]
        return c[r]
    counts = Counter(); AB = Counter()
    for x in D:
        ids = tuple(local_id(p, x[st:st+size]) for p, (st, size, _, _) in enumerate(info)) + (sum(1 for t in x[used:] if t),)
        assert ids in col_index, ('coset type missing from System', marks, ids)
        counts[ids] += 1
        AB[int(x[0] != 0), sum(1 for t in x if t)] += 1
    U = 1
    for sp in spans: U *= len(sp)
    vec = [0]*s.dim
    for ids, c in counts.items():
        assert c % U == 0
        vec[col_index[ids]] = c // U
    # (0) weights reproduce the enumerator
    for key in set(AB) | {k for w in s.weights for k in w}:
        assert sum(v*w[key] for v, w in zip(vec, s.weights)) == AB[key], ('enumerator', marks, key)
    columns = list(expand(s))
    # (1) all M rows vanish, (2) all T rows nonnegative
    nM = nT = 0; minT = None
    for pos in product(*(range(d+1) for d in s.sizes)):
        name = ','.join(map(str, pos))
        mrow = read_row(s, columns, None, 'M'+name)
        assert sum(a*b for a, b in zip(mrow, vec)) == 0, ('M row does not vanish', marks, pos)
        nM += 1
        trow = read_row(s, columns, None, 'T'+name)
        val = sum(a*b for a, b in zip(trow, vec))
        assert val >= 0, ('T row negative', marks, pos, val)
        nT += 1
    # (3) target as in check_system vs direct
    for sign in (1, -1):
        polys = []
        for j in range(m+1):
            a, b = s.count(0, 2*j), s.count(1, 2*j+2)
            polys.append([(-1)**j * 7**(m-j) * (3*x + sign*y) for x, y in zip(a, b)])
        for k in range(m+1):
            got = sum(vec[i]*sum(comb(m-j, k-j)*polys[j][i] for j in range(k+1)) for i in range(s.dim))
            # direct: coefficient of x^k (1-x)^(m-k) in 7^m (3A + sB), A = sum A_j (-x/7)^j
            direct = sum(comb(m-j, k-j) * (-1)**j * 7**(m-j) * (3*AB[0, 2*j] + sign*AB[1, 2*j+2]) for j in range(k+1))
            assert got == direct
    assert sum(AB[0, 2*j] for j in range(m+1)) + sum(AB[1, 2*j+2] for j in range(m+1)) == len(D)
    # (4) signs form a group
    for _ in range(300):
        x, y = rng.choice(D), rng.choice(D)
        assert sign_ok(x, y), 'g(x) g(y) != g(x+y)'
    for g in gens:
        for h in gens:
            for c in (1, 2, 3):
                assert sign_ok(smul(c, g), h)
    stats['codes'] += 1; stats['M'] += nM; stats['T'] += nT
    # (5) filters on codes that satisfy the hypotheses
    w2 = [x for x in D if sum(1 for t in x if t) == 2]
    w4 = {x for x in D if sum(1 for t in x if t) == 4}
    if w2: return
    marked_sites = set(range(used))
    block_tetrads = set()
    for (st, size, dims, rows) in info:
        if not rows: continue
        emb = [(0,)*st + r + (0,)*(N-st-size) for r in rows]
        for u in span(emb, N):
            if sum(1 for t in u if t) == 4: block_tetrads.add(u)
    occurring = set(counts)
    def kept(minimum, exclude=''):
        sf = System(n, marks, minimum)
        cols = list(sf.columns)
        if exclude:
            def forbidden(a):
                if not a[0] or sum(a) != 6: return False
                return exclude == 'no6' or (exclude == 'unpaired' and a[1] == 1) or (exclude == 'avoid' and a[2] > 0)
            cols = [ids for ids, col in zip(sf.columns, expand(sf)) if not any(forbidden(a) for a, v in col if v)]
        return set(cols), sf
    six_root = [x for x in D if x[0] and sum(1 for t in x if t) == 6]
    # minimum 6 family: every tetrad of the code lies in a marked block
    if w4 == block_tetrads:
        ks, _ = kept(6)
        ok = occurring <= ks
        checks['min6', ok] += 1
        if not ok: print('!! min-6 filter drops an occurring coset', marks, sorted(occurring-ks)[:3])
        if marks[0] == 's1' and not six_root:
            ks, _ = kept(6, 'no6'); ok = occurring <= ks; checks['no6', ok] += 1
            if not ok: print('!! no6 drops an occurring coset', marks)
        if marks == ('w6',):
            if not any(sum(1 for t in y[1:6] if t) == 1 for y in six_root):
                ks, _ = kept(6, 'unpaired'); ok = occurring <= ks; checks['unpaired', ok] += 1
                if not ok: print('!! unpaired drops an occurring coset', marks)
        if marks[0] == 'w6' and len(marks) == 2:
            st, size = info[1][0], info[1][1]
            if not any(any(y[st:st+size]) for y in six_root):
                ks, _ = kept(6, 'avoid'); ok = occurring <= ks; checks['avoid', ok] += 1
                if not ok: print('!! avoid drops an occurring coset', marks)
    # minimum 4 family (plain block marks only): tetrads either inside one marked block or disjoint from marked sites
    if all(k[0] in 'sder' for k in marks):
        fine = all((x in block_tetrads) or all(x[i] == 0 for i in marked_sites) for x in w4)
        if fine:
            ks, sf = kept(4)
            ok = occurring <= ks
            checks['min4', ok] += 1
            if not ok: print('!! min-4 filter drops an occurring coset', marks, sorted(occurring-ks)[:3])
            outside = sum(1 for x in w4 if x not in block_tetrads)
            a4ids = [ids for ids, a in zip(sf.columns, sf.a4) if a]
            got = sum(counts[i] for i in a4ids)//U
            assert got == outside, ('a4 column is not the unmarked tetrad count', marks, got, outside)
            checks['a4 == number of unmarked weight-4 words', True] += 1

if __name__ == '__main__':
    rng = random.Random(20261222)
    stats = Counter(); checks = Counter()
    budget = float(sys.argv[1]) if len(sys.argv) > 1 else 240
    jobs = [(('s1',), 12), (('w6',), 12), (('w6',), 14), (('p10',), 12), (('p10',), 14), (('c4_2',), 12), (('c4_3',), 12),
            (('c44_22',), 12), (('c44_23',), 12), (('c44_23',), 14), (('c6_2',), 12), (('c6_3',), 12), (('c6_4',), 12),
            (('s1', 'd4'), 12), (('s1', 'r8'), 12), (('s1', 'r12'), 14), (('w6', 'd4'), 12), (('w6', 'r8'), 14),
            (('w6', 'd6'), 12), (('s1', 'd6'), 12), (('s1', 'e5'), 12), (('s1', 'u12'), 14), (('s1', 'v10'), 12),
            (('s1', 'e7'), 12), (('s1', 'd8'), 12), (('d4',), 12), (('d6',), 12), (('e5',), 12), (('e7',), 12), (('d8',), 12),
            (('d4', 'e5'), 12), (('e5', 'r8'), 14), (('s1', 'd4', 'e5'), 12), (('c4_2', 'd4'), 12), (('c44_22', 'd4'), 14),
            (('s1', 'r8', 'e5'), 14), (('d6', 'd4'), 12), (('s1', 'd4', 'd6'), 12), (('s1',), 14), (('c4_3', 'd4'), 14)]
    t0 = time.time(); rounds = 0
    per = Counter()
    while time.time() - t0 < budget:
        for marks, N in jobs:
            test(marks, N, rng, stats, checks); per[marks, N] += 1
            if time.time() - t0 > budget: break
        rounds += 1
    print('codes', stats['codes'], 'M rows evaluated', stats['M'], 'T rows evaluated', stats['T'], 'rounds', rounds)
    print('distinct (marks, N) exercised:', len(per))
    for k in sorted(checks, key=str): print('  filter check', k, checks[k])
