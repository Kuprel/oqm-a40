"""Independent audit of the column sets of all 139 systems."""
import sys, time
from collections import Counter
from itertools import product
from split_bounds import System, local, block_size
from check_bounds import expand
import refine

def my_columns(marks, minimum):
    parts = [local(name, int(i == 0)) for i, name in enumerate(marks)]
    rest = 26 - sum(sum(p[0]) for p in parts)
    assert rest >= 0
    restcols = [{(j,): 1} for j in range(rest+1)]
    parts.append(((rest,), restcols))
    sizes = sum((p[0] for p in parts), ())
    out = {}
    dropped_parity = dropped_small = dropped_marked4 = 0
    for ids in product(*(range(len(cs)) for _, cs in parts)):
        col = Counter()
        for factors in product(*(cs[i].items() for (_, cs), i in zip(parts, ids))):
            w = sum((k for k, _ in factors), ())
            m = 1
            for _, v in factors: m *= v
            assert m > 0
            col[w] += m
        tot = {sum(w) for w in col}
        par = {t % 2 for t in tot}
        assert len(par) == 1, 'mixed parity'
        mn = min(tot)
        if mn % 2:
            dropped_parity += 1; continue
        # zero-coset test by content, not by index
        marked_zero = all(any(sum(k) == 0 for k in cs[i]) for (_, cs), i in zip(parts[:-1], ids[:-1]))
        if minimum == 6:
            if mn in (2, 4):
                dropped_small += 1; continue
        elif minimum == 4:
            if mn == 2:
                dropped_small += 1; continue
            if mn == 4 and not marked_zero:
                dropped_marked4 += 1; continue
        else:
            raise ValueError
        out[ids] = col
    return sizes, parts, out, (dropped_parity, dropped_small, dropped_marked4)

def my_forbidden(exclude, sizes, marks):
    def f(w):
        if w[0] != 1 or sum(w) != 6:
            return False
        if exclude == 'no6':
            return True
        if exclude == 'unpaired':
            assert marks == ('w6',) and sizes[:2] == (1, 5)
            return w[1] == 1
        if exclude == 'avoid':
            assert marks[0] == 'w6' and sizes[:2] == (1, 5) and len(marks) == 2
            assert sizes[2] == block_size(marks[1]) and marks[1][0] in 'dr'
            return w[2] > 0
        raise ValueError(exclude)
    return f

tot_dim = 0
t0 = time.time()
problems = 0
for idx, (marks, minimum, cap, exclude) in enumerate(refine.plans()):
    s = refine.system(marks, minimum, exclude)
    sizes, parts, cols, dropped = my_columns(marks, minimum)
    assert tuple(s.sizes) == tuple(sizes), (marks, s.sizes, sizes)
    assert sizes[0] == 1 and sum(sizes) == 26
    removed = []
    if exclude:
        f = my_forbidden(exclude, sizes, marks)
        for ids in list(cols):
            if any(f(w) for w in cols[ids]):
                removed.append((ids, sorted(w for w in cols[ids] if f(w))))
                del cols[ids]
    # compare id sets
    code_ids = list(s.columns)
    if len(set(code_ids)) != len(code_ids) or set(code_ids) != set(cols):
        problems += 1
        print('COLUMN SET MISMATCH', idx, marks, minimum, exclude, len(code_ids), len(cols))
    # compare expansions, weights, unit, a4
    ex = list(expand(s))
    assert len(ex) == s.dim == len(s.weights) == len(s.unit) == len(s.a4)
    seen = Counter()
    for j, (ids, col) in enumerate(zip(s.columns, ex)):
        c = Counter()
        for w, m in col:
            assert len(w) == len(sizes) and all(0 <= a <= n for a, n in zip(w, sizes)), 'weight tuple shape'
            c[w] += m
        assert c == cols[ids], ('expand mismatch', idx, ids)
        wt = Counter()
        for w, m in c.items():
            wt[w[0], sum(w)] += m
        assert wt == Counter({k: v for k, v in s.weights[j].items() if v}), ('weights mismatch', idx, ids)
        zero = int(all(i == 0 for i in ids))
        assert s.unit[j] == zero == int((0,)*len(sizes) in c), ('unit', idx, ids)
        if minimum == 4:
            a4 = int(all(i == 0 for i in ids[:-1]) and ids[-1] == 4)
            # by content: zero cosets on marks, rest weight 4
            assert s.a4[j] == a4
            if a4:
                assert min(sum(w) for w in c) == 4 and all(w[-1] == 4 for w in c)
        seen[tuple(sorted(c.items()))] += 1
    dups = sum(v-1 for v in seen.values() if v > 1)
    assert sum(s.unit) == 1
    if minimum == 4:
        # index 0 of every marked part must be the unique zero coset
        for (_, cs) in parts[:-1]:
            z = [i for i, c in enumerate(cs) if any(sum(k) == 0 for k in c)]
            assert z == [0], ('zero coset index', marks, z)
    tot_dim += s.dim
    extra = ''
    if exclude:
        prof = Counter(w for _, ws in removed for w in ws)
        extra = f' removed={len(removed)} forbidden-word profiles={dict(prof)}'
    if minimum == 6 or dups or cap is not None and False:
        print(f'{idx:3d} {marks} min={minimum} excl={exclude!r} sizes={sizes} dim={s.dim} dropped(par,small,marked4)={dropped} identical-columns={dups}{extra}')
    elif dups:
        print(idx, marks, 'identical columns', dups)
print('total dim', tot_dim, 'x26 =', tot_dim*26, 'problems', problems, 'time', round(time.time()-t0, 1))
