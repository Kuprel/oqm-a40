"""Test the n=25 case analysis on actual Hermitian self-dual codes of length 26.

For a random code with planted structure and a chosen root, classify the
tetrad components and the weight-six words through the root exactly as the
written proof does, select the systems the proof would apply, and check that

  * every coset of the marked subcode has one of the columns kept by that
    system (so the dropped columns really have count zero), and
  * the code satisfies the claimed bound |B(t)| <= 3 A(t), tested through the
    Bernstein coefficients that the certificates prove nonnegative.

This is a test of the modelling, not part of the proof.
"""
from collections import Counter
from math import comb
import json
import random
import sys
import time

import numpy as np

from check_bounds import expand
from coverage import applies, cases
from refine import plans, system, repeated
from split_bounds import block_size

N = 26
M = 12
MUL = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
INV = (0, 1, 3, 2)
LOW = np.uint64((4**N-1)//3)


def add(x, y):
    return tuple(a ^ b for a, b in zip(x, y))


def scale(c, x):
    return tuple(MUL[c][a] for a in x)


def herm(x, y):
    s = 0
    for a, b in zip(x, y):
        s ^= MUL[MUL[a][a]][b]
    return s


def rref(rows):
    rows = [list(r) for r in rows]
    piv = []
    r = 0
    for c in range(N):
        p = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        inv = INV[rows[r][c]]
        rows[r] = [MUL[inv][a] for a in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                f = rows[i][c]
                rows[i] = [a ^ MUL[f][b] for a, b in zip(rows[i], rows[r])]
        piv.append(c)
        r += 1
    return [tuple(x) for x in rows[:r]], piv


def rank(rows):
    return len(rref(rows)[0]) if rows else 0


def dual_basis(rows):
    """Basis of all v with <r,v>=0 for the given rows."""
    if not rows:
        return [tuple(int(i == j) for j in range(N)) for i in range(N)]
    red, piv = rref([tuple(MUL[a][a] for a in r) for r in rows])
    out = []
    for f in range(N):
        if f in piv:
            continue
        v = [0]*N
        v[f] = 1
        for row, p in zip(red, piv):
            v[p] = row[f]
        out.append(tuple(v))
    return out


def complete(basis, rng):
    basis = list(basis)
    for a in basis:
        for b in basis:
            if herm(a, b):
                raise ArithmeticError('planted words are not orthogonal')
    if rank(basis) != len(basis):
        raise ArithmeticError('planted words are dependent')
    while len(basis) < N//2:
        ns = dual_basis(basis)
        while True:
            v = (0,)*N
            for b in ns:
                v = add(v, scale(rng.randrange(4), b))
            if sum(a != 0 for a in v) % 2:
                continue
            if rank(basis+[v]) == len(basis)+1:
                break
        basis.append(v)
    return basis


def pack(v):
    return sum(a << (2*j) for j, a in enumerate(v))


def unpack(w):
    w = int(w)
    return tuple((w >> (2*j)) & 3 for j in range(N))


def enumerate_words(basis):
    """Index is sum c_k 4^k, so the first basis vectors are innermost."""
    words = np.zeros(1, dtype=np.uint64)
    for b in basis:
        ps = [np.uint64(pack(scale(c, b))) for c in range(4)]
        words = np.concatenate([words ^ p for p in ps])
    return words


def support_mask(sites):
    return np.uint64(sum(1 << (2*j) for j in sites))


def sites_of(mask):
    mask = int(mask)
    return tuple(j for j in range(N) if (mask >> (2*j)) & 1)


class Skip(Exception):
    pass


def classify(basis):
    """Tetrad components with their types, and the weight-six words."""
    words = enumerate_words(basis)
    nz = (words | (words >> np.uint64(1))) & LOW
    wt = np.bitwise_count(nz)
    if np.any(wt[1:] < 4):
        raise Skip('minimum weight below four')
    tet = words[wt == 4]
    six = words[wt == 6]
    del words, wt
    supports = sorted({sites_of((int(w) | (int(w) >> 1)) & int(LOW)) for w in tet})
    parent = list(range(N))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a
    for s in supports:
        for j in s[1:]:
            parent[find(j)] = find(s[0])
    comps = {}
    for s in supports:
        comps.setdefault(find(s[0]), [set(), 0])
        comps[find(s[0])][0].update(s)
        comps[find(s[0])][1] += 1
    tets = [unpack(w) for w in tet]
    result = []
    for sites, lines in comps.values():
        size = len(sites)
        kind = None
        if size % 2 == 0 and lines == comb(size//2, 2):
            kind = 'd'+str(size)
        elif (size, lines) in ((5, 5), (7, 7)):
            kind = 'e'+str(size)
        inside = [t for t in tets if all(j in sites for j in range(N) if t[j])]
        sub = rref(inside)[0]
        if kind is None:
            if 2*len(sub) == size:
                raise Skip('self-dual factor')
            raise ArithmeticError(f'unclassified tetrad component {size} sites, {lines} lines')
        expect = {'d': size//2-1, 'e': (size-1)//2}[kind[0]]
        if len(sub) != expect:
            raise ArithmeticError(f'{kind} with subcode of dimension {len(sub)}')
        result.append((kind, tuple(sorted(sites)), sub))
    return result, [unpack(w) for w in six]


def enumerator(basis, root):
    words = enumerate_words(basis)
    nz = (words | (words >> np.uint64(1))) & LOW
    wt = np.bitwise_count(nz).astype(np.int64)
    hit = ((nz >> np.uint64(2*root)) & np.uint64(1)).astype(np.int64)
    a = np.bincount(wt[hit == 0], minlength=N+1)
    b = np.bincount(wt[hit == 1], minlength=N+1)
    return [int(a[2*j]) for j in range(M+1)], [int(b[2*j+2]) for j in range(M+1)]


def bernstein(a, b):
    """The numbers L_{s,k} that the certificates prove nonnegative."""
    out = []
    for sign in (1, -1):
        p = [(-1)**j * 7**(M-j) * (3*a[j]+sign*b[j]) for j in range(M+1)]
        out += [sum(comb(M-j, k-j)*p[j] for j in range(k+1)) for k in range(M+1)]
    return out


def mix(x):
    x = x.astype(np.uint64)
    x ^= x >> np.uint64(33)
    x *= np.uint64(0xff51afd7ed558ccd)
    x ^= x >> np.uint64(33)
    x *= np.uint64(0xc4ceb9fe1a85ec53)
    x ^= x >> np.uint64(33)
    return x


def coset_profiles(basis, sub, groups):
    """Profiles of the cosets of span(sub), as frozensets of (weights, mult)."""
    sub = rref(sub)[0] if sub else []
    order = list(sub)
    for b in basis:
        if rank(order+[b]) == len(order)+1:
            order.append(b)
    if len(order) != N//2:
        raise ArithmeticError('marked subcode is not inside the code')
    words = enumerate_words(order)
    nz = (words | (words >> np.uint64(1))) & LOW
    del words
    keys = np.zeros(len(nz), dtype=np.int64)
    for g in groups:
        keys *= 32
        if g:
            keys += np.bitwise_count(nz & support_mask(g)).astype(np.int64)
    del nz
    keys = keys.reshape(-1, 4**len(sub))
    with np.errstate(over='ignore'):
        h = mix(keys).sum(axis=1, dtype=np.uint64)
    _, first, counts = np.unique(h, return_index=True, return_counts=True)
    out = Counter()
    for i, c in zip(first, counts):
        col = Counter()
        for k in keys[i]:
            k = int(k)
            t = []
            for _ in groups:
                t.append(k % 32)
                k //= 32
            col[tuple(reversed(t))] += 1
        out[frozenset(col.items())] += int(c)
    return out


def normal_hits(x, block_sites):
    return sum(1 for j in block_sites if x[j])


def choose_marks(case, comps, root, sixes):
    """Yield (marks, minimum, cap, exclude, groups, subcode) as the proof selects them."""
    root_kind, others = case
    by_kind = {}
    for kind, sites, sub in comps:
        if root not in sites:
            by_kind.setdefault(kind, []).append((sites, sub))
    root_comp = next(((k, s, u) for k, s, u in comps if root in s), None)
    all_plans = PLANS
    through = list({tuple(bool(a) for a in x): x for x in sixes if x[root]}.values())

    def tail_groups(tail, pool):
        groups, sub = [], []
        for name in tail:
            if name[0] in 'ruv':
                tag = {'r': 'd4', 'u': 'd6', 'v': 'e5'}[name[0]]
                count = block_size(name)//block_size(tag)
            else:
                tag, count = name, 1
            g = []
            for _ in range(count):
                sites, u = pool[tag].pop()
                g += sites
                sub += u
            groups.append(tuple(g))
        return groups, sub

    def finish(marks, minimum, cap, exclude, head_groups, head_sub, tail, blocked=()):
        pool = {k: [c for c in v if c[0] not in blocked] for k, v in by_kind.items()}
        groups, sub = tail_groups(tail, pool)
        used = set(j for g in head_groups+groups for j in g)
        rest = tuple(j for j in range(N) if j not in used)
        return marks, minimum, cap, exclude, head_groups+groups+[rest], head_sub+sub

    # First the minimum-four layouts, in the order of the proof.
    for marks, minimum, cap, exclude in all_plans:
        if minimum != 4:
            break
        if applies(25, marks, 4, cap, case):
            if marks[0] == 's1':
                head, hsub = [(root,), ()], []
            else:
                _, sites, u = root_comp
                head, hsub = [(root,), tuple(j for j in sites if j != root)], list(u)
            yield finish(marks, minimum, cap, exclude, head, hsub, marks[1:])
            return
    if root_kind != 's1':
        raise ArithmeticError('rooted layout without a certificate')
    count = Counter(others)

    def six_head(x):
        return [(root,), tuple(j for j in range(N) if x[j] and j != root)], [x]

    if not others:
        if not through:
            yield finish(('s1',), 6, None, 'no6', [(root,), ()], [], ())
            return
        pairs = [(x, y) for x in through for y in through
                 if sum(1 for a, b in zip(x, y) if a and b) == 2]
        if not pairs:
            for x in through[:1]:
                yield finish(('w6',), 6, None, 'unpaired', *six_head(x), ())
            return
        for x, y in pairs[:1]:
            shared = next(j for j in range(N) if x[j] and y[j] and j != root)
            other = tuple(j for j in range(N) if (x[j] or y[j]) and j not in (root, shared))
            yield finish(('p10',), 6, None, '', [(root,), (shared,), other], [x, y], ())
        return
    if set(others) == {'d4'}:
        k = len(others)
        if not through:
            yield finish(('s1',)+repeated('d4', k), 6, None, 'no6', [(root,), ()], [], repeated('d4', k))
            return
        blocks = by_kind['d4']
        meeting = []
        for x in through:
            hit = [(normal_hits(x, s), s, u) for s, u in blocks if normal_hits(x, s)]
            if hit:
                meeting.append((x, sorted(hit)))
        if not meeting:
            for x in through[:1]:
                yield finish(('w6',)+repeated('d4', k), 6, None, 'avoid', *six_head(x), repeated('d4', k))
            return
        seen = set()
        for x, hit in meeting:
            if ''.join(str(h) for h, _, _ in hit) in seen:
                continue
            seen.add(''.join(str(h) for h, _, _ in hit))
            pattern = ''.join(str(h) for h, _, _ in hit)
            if pattern not in ('2', '3', '22', '23'):
                raise ArithmeticError(f'weight-six word meets D4 blocks as {pattern}')
            inside = set(j for _, s, _ in hit for j in s)
            head = [(root,)]+[tuple(s) for _, s, _ in hit]
            head.append(tuple(j for j in range(N) if x[j] and j != root and j not in inside))
            hsub = [x]+[w for _, _, u in hit for w in u]
            name = 'c'+'4'*len(hit)+'_'+pattern
            yield finish((name,)+repeated('d4', k-len(hit)), 6, None, '', head, hsub,
                         repeated('d4', k-len(hit)), [s for _, s, _ in hit])
        return
    if others == ('d6',):
        sites, u = by_kind['d6'][0]
        if not through:
            yield finish(('s1', 'd6'), 6, None, 'no6', [(root,), ()], [], ('d6',))
            return
        for x in through[:2]:
            b = normal_hits(x, sites)
            if b == 0:
                yield finish(('w6', 'd6'), 6, None, '', *six_head(x), ('d6',))
                continue
            if b not in (2, 3, 4):
                raise ArithmeticError(f'weight-six word meets D6 in {b} sites')
            head = [(root,), tuple(sites),
                    tuple(j for j in range(N) if x[j] and j != root and j not in sites)]
            yield finish(('c6_'+str(b),), 6, None, '', head, [x]+list(u), (), [sites])
        return
    if others == ('d4',)*5+('e5',):
        marks = ('s1', 'r8', 'r12', 'e5')
    else:
        marks = ('s1',)+sum((repeated(tag, c) for tag, c in sorted(count.items())), ())
    yield finish(marks, 6, None, '', [(root,), ()], [], marks[1:])


PLANS = list(plans())
INDEX = {p: j for j, p in enumerate(PLANS)}
CASE_OF = {(c[0], tuple(sorted(c[1]))): c for c in cases(25)}
_kept = {}


def kept_columns(plan):
    if plan not in _kept:
        marks, minimum, cap, exclude = plan
        s = system(marks, minimum, exclude)
        _kept[plan] = ({frozenset(col) for col in expand(s)}, s.sizes)
    return _kept[plan]


def test_code(basis, roots, log):
    comps, sixes = classify(basis)
    for root in roots:
        root_kind = next((k for k, s, _ in comps if root in s), 's1')
        others = tuple(sorted((k for k, s, _ in comps if root not in s), key=block_size))
        case = CASE_OF.get((root_kind, tuple(sorted(others))))
        if case is None:
            raise ArithmeticError(f'layout {root_kind}, {others} is not in the case list')
        a, b = enumerator(basis, root)
        if a[0] != 1 or sum(a) != 4**M or sum(b) != 3*4**M:
            raise ArithmeticError('bad totals')
        worst = min(bernstein(a, b))
        if worst < 0:
            raise ArithmeticError(f'BOUND VIOLATED by a code, root {root}')
        for marks, minimum, cap, exclude, groups, sub in choose_marks(case, comps, root, sixes):
            plan = (marks, minimum, cap, exclude)
            if plan not in INDEX:
                raise ArithmeticError(f'no certificate for {plan}')
            allowed, sizes = kept_columns(plan)
            if tuple(len(g) for g in groups) != tuple(sizes):
                raise ArithmeticError(f'group sizes {[len(g) for g in groups]} differ from {sizes}')
            actual = coset_profiles(basis, sub, groups)
            bad = [c for c in actual if c not in allowed]
            if bad:
                raise ArithmeticError(f'DROPPED COLUMN OCCURS for {plan}: {sorted(bad[0])[:6]}')
            log(dict(plan=INDEX[plan], marks=marks, exclude=exclude, root=root,
                     columns=len(actual), slack=str(worst)))


def plant(recipe, rng):
    """Planted tetrad blocks and weight-six words. Site 0 is the root."""
    words = []
    free = list(range(1, N))
    rng.shuffle(free)

    def take(k):
        out = free[:k]
        del free[:k]
        return out

    def word(entries):
        v = [0]*N
        for j, a in entries:
            v[j] = a
        return tuple(v)
    blocks = []
    for kind in recipe.get('blocks', ()):
        size = block_size(kind)
        s = take(size)
        blocks.append((kind, s))
        if kind[0] == 'd':
            for j in range(2, size, 2):
                words.append(word([(s[0], 1), (s[1], 1), (s[j], 1), (s[j+1], 1)]))
        elif kind == 'e5':
            words.append(word(zip(s, (1, 1, 1, 1, 0))))
            words.append(word(zip(s, (0, 1, 2, 3, 1))))
        elif kind == 'e7':
            for i in range(3):
                words.append(word((s[x-1], (x >> i) & 1) for x in range(1, 8)))
    reps = {(4, 2): (1, 1, 0, 0), (4, 3): (1, 2, 3, 0), (6, 2): (1, 1, 0, 0, 0, 0),
            (6, 3): (0, 1, 0, 1, 0, 1), (6, 4): (2, 3, 0, 1, 0, 1)}
    six = recipe.get('six')
    if six is not None:
        entries = [(0, 1)]
        used = 0
        for (kind, s), b in zip(blocks, six):
            entries += list(zip(s, reps[len(s), b]))
            used += b
        entries += [(j, 1) for j in take(5-used)]
        words.append(word(entries))
        if recipe.get('pair'):
            shared = next(j for j, a in entries[1:] if a)
            words.append(word([(0, 1), (shared, 1)]+[(j, 1) for j in take(4)]))
    if recipe.get('rooted'):
        kind = recipe['rooted']
        size = block_size(kind)
        s = [0]+take(size-1)
        if kind[0] == 'd':
            for j in range(2, size, 2):
                words.append(word([(s[0], 1), (s[1], 1), (s[j], 1), (s[j+1], 1)]))
        elif kind == 'e5':
            words.append(word(zip(s, (1, 1, 1, 1, 0))))
            words.append(word(zip(s, (0, 1, 2, 3, 1))))
        elif kind == 'e7':
            for i in range(3):
                words.append(word((s[x-1], (x >> i) & 1) for x in range(1, 8)))
    return words


def recipes():
    out = [dict(), dict(six=()), dict(six=(), pair=True)]
    for k in range(1, 7):
        base = ['d4']*k
        out.append(dict(blocks=base))
        if k <= 5:
            out.append(dict(blocks=base, six=()))
        for hits in ((2,), (3,), (2, 2), (2, 3)):
            if len(hits) <= k and 6+4*k-sum(hits) <= 26:
                out.append(dict(blocks=base, six=hits))
    out.append(dict(blocks=['d6']))
    out.append(dict(blocks=['d6'], six=()))
    for b in (2, 3, 4):
        out.append(dict(blocks=['d6'], six=(b,)))
    for marks in ('d4*5 e5', 'd4*3 d6', 'd4*3 d6*2', 'd4*2 d6', 'd4*2 d6*2 e5', 'd4 d6*3',
                  'd4 d6*2 e5', 'd4 d6 e5*3', 'd4 e5*4', 'd6*3', 'd6*4', 'd8', 'd6*3 e5',
                  'd6*2 e5*2', 'd6 e5*3', 'e5*4', 'e5*5', 'e5', 'e7', 'd6 d8', 'e5 e5',
                  'd4 e5', 'd10', 'd4 d8', 'e5 d6', 'd12', 'd8 d8'):
        blocks = []
        for part in marks.split():
            kind, _, c = part.partition('*')
            blocks += [kind]*int(c or 1)
        out.append(dict(blocks=blocks))
    for kind in ('d4', 'e5', 'd6', 'e7', 'd8', 'd10', 'd14', 'd20'):
        out.append(dict(rooted=kind))
        out.append(dict(rooted=kind, blocks=['d4']))
        out.append(dict(rooted=kind, blocks=['e5']))
    return out


def main(seed, worker, workers, rounds, dest):
    rs = recipes()[worker::workers]
    with open(dest, 'a') as f:
        def log(row):
            f.write(json.dumps(row)+'\n')
            f.flush()
        for r in range(rounds):
            rng = random.Random(1000003*seed+1009*r+worker)
            for recipe in rs:
                t = time.time()
                try:
                    basis = complete(plant(recipe, rng), rng)
                    roots = [0] if r % 3 else [0]+rng.sample(range(1, N), 1)
                    test_code(basis, roots, log)
                except Skip as e:
                    log(dict(skip=str(e), recipe=recipe))
                    continue
                log(dict(done=recipe, seconds=round(time.time()-t, 1)))


if __name__ == '__main__':
    main(*map(int, sys.argv[1:5]), sys.argv[5])
