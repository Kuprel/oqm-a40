"""Export the case trees for a root in no tetrad (Bound27.Tree) as JSON.

Usage: python3 -B gen/tree_export.py <set> <out.json>    (set 27: 28 sites; set 25: 26 sites)

The enumerations are ports of the Lean definitions in Bound27/Tree.lean (same order), so
that every placement the kernel lists gets its certificate. A placement's child is found
by its span: the sites are regrouped as in bound27/tree.py (colour refinement depends only
on the span), and the reduced rows are compared with those of the designs the replay
(check27.py, or refine.py at 25) walks into.

Output: {"N", "designs": [[name, system]], "nodes": [...], "tops": [...]} where system
indices are those of data/b<set>/S<i>.json.
"""
import json, os, sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
A40 = HERE.parent.parent
which, out = sys.argv[1], sys.argv[2]
os.environ['A40_RECOMPUTE'] = '1'
sys.path.insert(0, str(A40 / 'bound27'))
from tree import regroup_order, reduced, span, merged as merged27   # noqa: E402
import designs as D27                                                 # noqa: E402

N = 28 if which == '27' else 26
DATA = HERE.parent / 'data'
MUL = D27.MUL

# ---------------------------------------------------------------- systems
systems = []
i = 0
while (DATA / f'b{which}' / f'S{i}.json').exists():
    systems.append(json.load(open(DATA / f'b{which}' / f'S{i}.json'))['source'])
    i += 1
by_key = {}
for s in systems:
    key = (tuple(s['marks']), s['minimum'], s['cap'], tuple(s['exclude']))
    assert key not in by_key
    by_key[key] = s['index']


def sys_index(marks, minimum, cap, exclude):
    return by_key[(tuple(marks), minimum, cap, tuple(exclude))]


def root_part(i):
    return json.load(open(DATA / f'b{which}' / f'S{i}.json'))['parts'][0]

# ---------------------------------------------------------------- Lean ports
HITS = {('d', 2): [2, 3], ('d', 3): [2, 3, 4], ('d', 4): [2, 4, 5], ('d', 5): [2, 5], 'e5': [3], 'e7': [3]}
REP = {(('d', 2), 2): [1, 1, 0, 0], (('d', 2), 3): [1, 2, 3, 0],
       (('d', 3), 2): [1, 1, 0, 0, 0, 0], (('d', 3), 3): [0, 1, 0, 1, 0, 1],
       (('d', 3), 4): [2, 3, 0, 1, 0, 1], ('e5', 3): [0, 0, 1, 1, 1],
       (('d', 4), 2): [1, 1, 0, 0, 0, 0, 0, 0], (('d', 4), 4): [0, 1, 0, 1, 0, 1, 0, 1],
       (('d', 4), 5): [2, 3, 0, 1, 0, 1, 0, 1], (('d', 5), 2): [1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
       (('d', 5), 5): [0, 1, 0, 1, 0, 1, 0, 1, 0, 1], ('e7', 3): [0, 0, 1, 0, 1, 1, 0]}


def tsize(t):
    return 2 * t[1] if isinstance(t, tuple) else int(t[1])


def block_rows(t):
    if isinstance(t, tuple):
        k = t[1]
        return [[1 if i // 2 == 0 or i // 2 == j + 1 else 0 for i in range(2 * k)] for j in range(k - 1)]
    if t == 'e5':
        return [[1, 1, 1, 1, 0], [0, 1, 2, 3, 1]]
    return [[((i + 1) >> b) % 2 for i in range(7)] for b in range(3)]


def kind(name):
    """Python mark name -> (block type, count), or None."""
    if name in ('e5', 'e7'):
        return name, 1
    if name[0] == 'd' and name[1:].isdigit():
        return ('d', int(name[1:]) // 2), 1
    if name[0] in 'ruv' and name[1:].isdigit():
        t = {'r': ('d', 2), 'u': ('d', 3), 'v': 'e5'}[name[0]]
        return t, int(name[1:]) // tsize(t)
    return None


def name_of(t, c):
    base = 'd%d' % tsize(t) if isinstance(t, tuple) else t
    if c == 1:
        return base
    return {('d', 2): 'r', ('d', 3): 'u', 'e5': 'v'}[t] + str(c * tsize(t))


def words_w(m, w):
    if m == 0:
        return [[]] if w == 0 else []
    out = [[0] + x for x in words_w(m - 1, w)]
    if w:
        out += [[a] + x for a in (1, 2, 3) for x in words_w(m - 1, w - 1)]
    return out


def group_words(dims, ws):
    if not dims and not ws:
        return [[]]
    if not dims or not ws:
        return []
    return [a + r for a in words_w(dims[0], ws[0]) for r in group_words(dims[1:], ws[1:])]


def splits_of(hs, c, w):
    if not hs:
        return [[]] if w == 0 else []
    h = hs[0]
    out = []
    for j in range(c + 1):
        if j * h <= w:
            out += [[h] * j + r for r in splits_of(hs[1:], c - j, w - j * h)]
    return out


def meet_choices(others, ws):
    if not others and not ws:
        return [[]]
    if not others or not ws:
        return []
    k = kind(others[0])
    if k is None:
        return []
    t, c = k
    return [[hs] + r for hs in splits_of(HITS.get(t, []), c, ws[0]) for r in meet_choices(others[1:], ws[1:])]


def left_marks(others, js):
    if not others:
        return []
    if not js:
        return list(others)
    k = kind(others[0])
    if k is None:
        head = [others[0]]
    else:
        t, c = k
        r = max(c - js[0], 0)
        head = [] if r == 0 else [name_of(t, r)]
    return head + left_marks(others[1:], js[1:])


def mul4(a, b):
    return MUL[a][b] if a < 4 and b < 4 else 0


def inner4(x, y):
    s = 0
    for a, b in zip(x, y):
        s ^= mul4(mul4(a, a), b)
    return s


def used_blocks(others, meets):
    out = []
    for m, hs in zip(others, meets):
        k = kind(m)
        if k is not None:
            out += [(k[0], h) for h in hs]
    return out


def place_of(dims, drows, others, v, meets, fresh):
    used = used_blocks(others, meets)
    n0 = sum(dims)
    sizes = [tsize(t) for t, _ in used]
    total = n0 + sum(sizes) + fresh
    offs = [n0]
    for s in sizes:
        offs.append(offs[-1] + s)
    z = list(v) + [a for t, h in used for a in REP[(t, h)]] + [1] * fresh

    def pad(off, r):
        return [0] * off + list(r) + [0] * max(total - off - len(r), 0)
    rows = [pad(0, r) for r in drows]
    for (t, h), off in zip(used, offs):
        rows += [pad(off, r) for r in block_rows(t)]
    rows.append(z)
    return rows, left_marks(others, [len(hs) for hs in meets]), used


def msize(name):
    t, c = kind(name)
    return c * tsize(t)


def placements(dims, drows, others, tau):
    g = len(dims)
    out = []
    for v in group_words(dims, tau[:g]):
        if v[:1] != [1]:
            continue
        for meets in meet_choices(others, tau[g:g + len(others)]):
            rows, left, used = place_of(dims, drows, others, v, meets, tau[-1] if tau else 0)
            z = rows[-1]
            if len(z) + sum(msize(m) for m in left) <= N and all(inner4(r, z) == 0 for r in rows[:-1]):
                out.append((rows, left, used))
    return out


def compositions(k, w):
    if k == 0:
        return [[]] if w == 0 else []
    return [[a] + r for a in range(w + 1) for r in compositions(k - 1, w - a)]


def root_types(others):
    return [[1] + c for c in compositions(len(others) + 1, 5)]

# ---------------------------------------------------------------- linear algebra over F4
INV = (0, 1, 3, 2)


def solve(target, rows):
    """Coefficients c with sum c_i rows_i = target, or None."""
    n = len(target)
    k = len(rows)
    # augmented elimination tracking combinations
    aug = [(list(r), [1 if j == i else 0 for j in range(k)]) for i, r in enumerate(rows)]
    piv = []
    lead = 0
    for col in range(n):
        p = next((i for i in range(lead, k) if aug[i][0][col]), None)
        if p is None:
            continue
        aug[lead], aug[p] = aug[p], aug[lead]
        inv = INV[aug[lead][0][col]]
        aug[lead] = ([mul4(inv, a) for a in aug[lead][0]], [mul4(inv, a) for a in aug[lead][1]])
        for i in range(k):
            if i != lead and aug[i][0][col]:
                c = aug[i][0][col]
                aug[i] = ([a ^ mul4(c, b) for a, b in zip(aug[i][0], aug[lead][0])],
                          [a ^ mul4(c, b) for a, b in zip(aug[i][1], aug[lead][1])])
        piv.append(col)
        lead += 1
        if lead == k:
            break
    t = list(target)
    coef = [0] * k
    for i, col in enumerate(piv):
        if t[col]:
            c = t[col]
            t = [a ^ mul4(c, b) for a, b in zip(t, aug[i][0])]
            coef = [a ^ mul4(c, b) for a, b in zip(coef, aug[i][1])]
    if any(t):
        return None
    return coef


def lin(n, cs, rows):
    out = []
    for j in range(n):
        acc = 0
        for c, r in zip(cs, rows):
            acc ^= mul4(c, r[j] if j < len(r) else 0)
        out.append(acc)
    return out


def permute(order, r):
    return [r[i] if i < len(r) else 0 for i in order]


def cert(rows, order, child_rows):
    n = len(order)
    Q = [permute(order, r) for r in rows]
    fwd = [solve(r, Q) for r in child_rows]
    bwd = [solve(q, child_rows) for q in Q]
    if any(c is None for c in fwd + bwd):
        return None
    assert all(lin(n, c, Q) == list(r) for c, r in zip(fwd, child_rows))
    assert all(lin(n, c, child_rows) == q for c, q in zip(bwd, Q))
    assert sorted(order) == list(range(n)) and order[0] == 0
    return {'order': order, 'fwd': fwd, 'bwd': bwd}

# ---------------------------------------------------------------- designs


def lean_design(name):
    """The rows of the Lean design (reduced, as design_export writes them) and dims."""
    f = DATA / 'designs' / which / f'{name}.json'
    if not f.exists():
        raise KeyError(name)
    d = json.load(open(f))
    return d['dims'], d['rows']


def py_design(name):
    if which == '27':
        from tree import root_design
        return root_design(name)
    if name == 'w6':
        return (1, 5), [(1,) * 6]
    import importlib.util
    spec = importlib.util.spec_from_file_location('short_spans25', A40 / 'bound25' / 'short_spans.py')
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.design(name)


def canon(rows):
    dims, new, order = regroup_order([tuple(r) for r in rows])
    return tuple(dims), reduced(new), order

# ---------------------------------------------------------------- the walk
if which == '27':
    import gzip
    import check27
    from check27 import Coverage
    from coverage import cases
    from tree import subspaces, tname, register
    keys = {}
    with gzip.open(A40 / 'bound27' / 'bounds27.jsonl.gz', 'rt') as f:
        for line in f:
            marks, minimum, cap, exclude, proofs = json.loads(line)
            keys[(tuple(marks), minimum, cap, tuple(exclude))] = None
    cov = Coverage(keys)

    def node_system(marks):
        found = cov.classes.get(cov.class_of(marks), [])
        assert len(found) == 1, marks
        return sys_index(*found[0])

    def node_children(marks, tau):
        """Python's children of a split: {canon key: registered name}."""
        res = {}
        for dims, rows, left in subspaces(marks, tuple(tau))[0]:
            name = register(dims, rows)
            c = canon(rows)
            res[(c[0], c[1], tuple(merged27(left)))] = name
        return res
    merged = merged27
else:
    def node_system(marks):
        found = [s['index'] for s in systems if tuple(s['marks']) == tuple(marks) and s['minimum'] == 6]
        assert len(found) == 1, (marks, found)
        return found[0]
    merged = merged27


def excl_parse(name):
    flag = name.endswith('!')
    name = name.rstrip('!')
    if name[0] == 't' and name[1:].replace('.', '').isdigit():
        return ('exact', [int(a) for a in name[1:].split('.')]), flag
    return (name,), flag


nodes = {}     # key (design, others tuple, free) -> record
order_keys = []


def standing(dims, others, ex):
    e = ex[0]
    if e[0] == 'exact':
        w = e[1]
        return (len(w) == len(dims) + len(others) + 1 and w[:1] == [1] and sum(w) == 6
                and any(w[len(dims):len(dims) + len(others)]))
    if e[0] == 'avoid':
        return len(dims) == 2 and len(others) > 0
    return False


def get_node(design, others, free):
    key = (design, tuple(others), free)
    if key in nodes:
        return key
    marks = (design,) + tuple(others)
    si = node_system(marks)
    src = systems[si]
    dims, rows = lean_design(design)
    rec = {'design': design, 'others': list(others), 'free': free, 'sys': si, 'splits': []}
    nodes[key] = rec
    order_keys.append(key)
    for name in src['exclude']:
        ex = excl_parse(name)
        if free and standing(dims, others, ex):
            continue
        if ex[0][0] == 'exact':
            tau = ex[0][1]
        elif ex[0][0] == 'unpaired':
            tau = [1, 1, 4]
        else:
            raise ValueError(f'cannot split {name} at {marks}')
        kids = node_children(marks, tau) if which == '27' else None
        certs = []
        for prow, left, used in placements(dims, rows, list(others), tau):
            c = canon(prow)
            if which == '27':
                child = kids.get((c[0], c[1], tuple(left)))
                assert child is not None, (marks, tau, prow)
            else:
                child = 'p10'
            ck = get_node(child, left, free)
            cdims, crows = lean_design(child)
            cc = None
            if which == '27':
                cc = cert(prow, list(c[2]), crows)
            if cc is None:
                cc = match_cert(prow, child)
            assert cc is not None, (marks, tau, child, prow)
            cc['child'] = ck
            certs.append(cc)
        rec['splits'].append({'tau': tau, 'certs': certs})
    return key


def match_cert(prow, target):
    """A site order mapping the placement onto the target design, by colours, then search."""
    cdims, crows = lean_design(target)
    tdims, trows = py_design(target)
    cp = canon(prow)
    ct = canon(trows)
    n = len(prow[0])
    if cp[0] == ct[0] and cp[1] == ct[1]:
        inv_t = [0] * n
        for j, s in enumerate(ct[2]):
            inv_t[s] = j
        order = [cp[2][inv_t[i]] for i in range(n)]
        c = cert(prow, order, crows)
        if c is not None:
            return c
    # search: target site i -> placement site, same colour, rows checked at the end
    from itertools import permutations
    colp = colours(prow)
    colt = colours([list(r) for r in crows])
    classes = {}
    for i in range(n):
        classes.setdefault(colt[i], []).append(i)
    pools = {}
    for i in range(n):
        pools.setdefault(colp[i], []).append(i)
    if sorted(Counter(colp).items()) != sorted(Counter(colt).items()):
        return None
    groups = sorted(classes)
    import itertools
    count = 0
    for perms in itertools.product(*[permutations(pools[g]) for g in groups]):
        order = [0] * n
        for g, p in zip(groups, perms):
            for i, s in zip(classes[g], p):
                order[i] = s
        count += 1
        if count > 2_000_000:
            return None
        if order[0] != 0:
            continue
        c = cert(prow, order, crows)
        if c is not None:
            return c
    return None


def colours(rows):
    n = len(rows[0])
    supports = Counter(tuple(i for i, a in enumerate(w) if a) for w in span([tuple(r) for r in rows], n))
    del supports[()]
    colour = [0] + [1] * (n - 1)
    while True:
        sig = [[] for _ in range(n)]
        for s, mult in supports.items():
            key = (tuple(sorted(colour[i] for i in s)), mult)
            for i in s:
                sig[i].append(key)
        full = [(colour[i], tuple(sorted(Counter(sig[i]).items()))) for i in range(n)]
        rank = {v: j for j, v in enumerate(sorted(set(full)))}
        new = [rank[v] for v in full]
        if len(set(new)) == len(set(colour)):
            return new
        colour = new


def pattern_name(used):
    if not used:
        return 'w6'
    digit = {('d', 2): '4', ('d', 3): '6', 'e5': '5', 'e7': '7', ('d', 4): '8', ('d', 5): 'A'}
    py = sorted((name_of(t, 1), h) for t, h in used)
    inv = {name_of(t, 1): digit[t] for t in digit}
    return 'c' + ''.join(inv[k] for k, _ in py) + '_' + ''.join(str(h) for _, h in py)


def top_of(others):
    om = list(merged(others))
    base = ('s1',) + tuple(om)
    if ('s1',) + tuple(om) and by_key.get((base, 6, None, ('no6',))) is not None:
        nosix = [sys_index(base, 6, None, ('no6',))]
    else:
        nosix = [sys_index(base, 6, None, ('no6', 'free6')), sys_index(base + ('w6',), 6, None, ('no6',))]
    splits = []
    for tau in root_types(om):
        certs = []
        for prow, left, used in placements([1], [], om, tau):
            free = bool(om) and all(a == 0 for a in tau[1:-1])
            target = pattern_name(used)
            ck = get_node(target, left, free)
            cc = match_cert(prow, target)
            assert cc is not None, (others, tau, target)
            cc['child'] = ck
            certs.append(cc)
        splits.append({'tau': tau, 'certs': certs})
    return {'layout': list(others), 'others': om, 'noSix': nosix, 'splits': splits}


def singleton_layouts():
    if which == '27':
        todo = set(cases(27))
        for key in sorted(cov.keys, key=repr):
            marks, minimum, cap, exclude = key
            if minimum == 4:
                todo -= {c for c in todo if check27.applies(marks, cap, c)}
        out = []
        for root, others in sorted(todo):
            if root != 's1':
                continue
            base = ('s1',) + merged(others)
            if cov.has(base, 6, None, ()):
                continue
            out.append(tuple(others))
        return out
    return [(), ] + [('d4',) * k for k in range(1, 7)] + [('d6',)]


tops = [top_of(o) for o in singleton_layouts()]

# topological order: children after parents
idx = {}
seen = set()
post = []


def visit(k):
    if k in seen:
        return
    seen.add(k)
    for s in nodes[k]['splits']:
        for c in s['certs']:
            visit(c['child'])
    post.append(k)


for k in order_keys:
    visit(k)
topo = post[::-1]
for j, k in enumerate(topo):
    idx[k] = j
design_list = []
dkey = {}
out_nodes = []
for k in topo:
    rec = nodes[k]
    part_sys = rec['sys']
    dk = (rec['design'], json.dumps(root_part(part_sys)))
    if dk not in dkey:
        dkey[dk] = len(design_list)
        design_list.append([rec['design'], part_sys])
    splits = [{'tau': s['tau'], 'certs': [dict(c, child=idx[c['child']]) for c in s['certs']]}
              for s in rec['splits']]
    for s in splits:
        for c in s['certs']:
            assert c['child'] > idx[k]
    out_nodes.append({'des': dkey[dk], 'others': rec['others'], 'free': rec['free'],
                      'sys': rec['sys'], 'splits': splits})
for t in tops:
    for s in t['splits']:
        for c in s['certs']:
            c['child'] = idx[c['child']]
Path(out).write_text(json.dumps({'N': N, 'designs': design_list, 'nodes': out_nodes, 'tops': tops}))
print('nodes', len(out_nodes), 'designs', len(design_list), 'tops', len(tops),
      'certs', sum(len(s['certs']) for n in out_nodes for s in n['splits']) +
      sum(len(s['certs']) for t in tops for s in t['splits']))
