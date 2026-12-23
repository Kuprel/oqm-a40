"""Follow the case trees on actual codes. A test, not part of the proof.

A code is built by planting the structure of one tree node (a design through
the root and tetrad blocks) and completing at random to a Hermitian self-dual
code. The code is then classified from scratch, as the written proof does:

  * its tetrad components give the layout;
  * for a singleton root, the words of weight six through the root select
    the sub-case (none / none meets a block / a meeting pattern);
  * at each node the cosets of the marked subcode are counted. Every coset
    must be a column of the node's system, sampled split MacWilliams rows must
    vanish and sampled positivity rows must be nonnegative;
  * if a word of an excluded type is present, the design spanned with that
    word must be one of the children that tree.children predicts (same
    groups and coset profiles), and the walk goes on there;
  * at a leaf every coset must be a kept column, and a few identities of the
    stored certificate must reproduce the directly computed coefficients.

Every code is also checked against the bound itself.

Usage: tree_test.py n seed worker workers rounds dest [all]
  With "all" no stored tree is used: every word type present is followed
  (for small n, where no trees exist).
"""
from collections import Counter
import glob
import json
import os
import random
import sys
import time
from pathlib import Path

import codes
from certify27 import name_of
from check_bounds import expand, read_row
from designs import BLOCK, _pairs, design, profiles, profiles_of
from refine_part import pieces as all_pieces
from split_bounds import block_size
from systems27 import system
from tree import (DIGIT, HITS, children, merged, pattern_node, patterns, regroup_order,
                  root_design, tname, unmerged)

HERE = Path(__file__).parent


def block_rows(kind):
    if kind in DIGIT:
        return BLOCK[DIGIT[kind]]
    if kind[0] == 'd':
        return _pairs(block_size(kind)//2)
    raise ValueError(kind)


def sites_needed(marks):
    return sum(root_design(marks[0])[0])+sum(6 if b == 'w6' else block_size(b) for b in marks[1:])


def plant(marks, rng):
    """Words realizing a node: the design on random sites with the root at 0, and blocks."""
    N = codes.N
    free = list(range(1, N))
    rng.shuffle(free)
    words = []

    def place(rows, sites):
        for r in rows:
            v = [0]*N
            for j, a in zip(sites, r):
                v[j] = a
            words.append(tuple(v))
    if sites_needed(marks) > N:
        raise ValueError(f'{marks} does not fit')
    dims, rows = root_design(marks[0])
    k = sum(dims)-1
    place(rows, [0]+free[:k])
    del free[:k]
    for name in marks[1:]:
        if name == 'w6':
            place([(1,)*6], free[:6])
            del free[:6]
            continue
        for kind, count in unmerged((name,)).items():
            for _ in range(count):
                size = block_size(kind)
                place(block_rows(kind), free[:size])
                del free[:size]
    return words


def norm(x, root):
    return codes.scale(codes.INV[x[root]], x)


class Walker:
    def __init__(self, n, basis, root, log, nodes, follow_all, rng):
        self.n, self.basis, self.root, self.log = n, basis, root, log
        self.nodes, self.follow_all, self.rng = nodes, follow_all, rng
        comps, sixes, (a, b) = codes.classify(basis, root)
        if a[0] != 1 or sum(a) != 4**codes.M or sum(b) != 3*4**codes.M:
            raise ArithmeticError('bad totals')
        self.direct = codes.bernstein(a, b)
        if min(self.direct) < 0:
            raise ArithmeticError('BOUND VIOLATED by a code')
        self.root_kind = next((k for k, s, _ in comps if root in s), 's1')
        self.blocks = [(k, s, u) for k, s, u in comps if root not in s]
        self.others = tuple(sorted((k for k, _, _ in self.blocks), key=lambda k: (block_size(k), k)))
        seen = {}
        for x in sixes:
            seen.setdefault(tuple(bool(v) for v in x), x)
        self.sixes = list(seen.values())
        self.through = [norm(x, root) for x in self.sixes if x[root]]
        self.visited = []

    # -- counting ---------------------------------------------------------
    def tail(self, marks, used):
        """Groups and generators for the marks after the first, from blocks not yet used."""
        pool = {}
        for k, s, u in self.blocks:
            if s not in used:
                pool.setdefault(k, []).append((s, u))
        groups, sub = [], []
        for name in marks:
            g = []
            for kind, count in unmerged((name,)).items():
                for _ in range(count):
                    s, u = pool[kind].pop()
                    g += s
                    sub += u
            groups.append(tuple(g))
        if any(pool.values()):
            raise ArithmeticError('a block is not marked')
        return groups, sub

    def count(self, marks, exclude, groups, sub):
        s = system(self.n, marks, 6, exclude)
        if tuple(len(g) for g in groups) != tuple(s.sizes):
            raise ArithmeticError(f'group sizes {[len(g) for g in groups]} differ from {s.sizes}')
        cols = list(expand(s))
        index = {frozenset(c): i for i, c in enumerate(cols)}
        counts = [0]*s.dim
        missing = []
        for col, c in codes.coset_profiles(self.basis, sub, groups).items():
            if col in index:
                counts[index[col]] += c
            else:
                missing.append(col)
        return s, cols, counts, missing

    def rows_ok(self, s, cols, counts, samples=24):
        used = Counter()
        for q, tag in ((4, 'M'), (2, 'T')):
            ps = list(s.positions(q))
            self.rng.shuffle(ps)
            for pos in ps[:samples]:
                name = tag+','.join(str(j) for part in pos for j in part)
                value = sum(x*y for x, y in zip(read_row(s, cols, None, name), counts) if y)
                if (tag == 'M' and value != 0) or value < 0:
                    raise ArithmeticError(f'row {name} is {value} on a code')
                used[tag] += 1
        return dict(used)

    def certificate(self, marks, exclude, s, cols, counts):
        key = [list(marks), 6, None, list(exclude)]
        f = HERE/'certs27'/(name_of(key)+'.json')
        if not f.exists():
            return None
        proofs = json.loads(f.read_text())[4]
        m = codes.M
        cache, tested = {}, 0
        for idx in sorted({m, 2*m+1, self.rng.randrange(2*m+2), self.rng.randrange(2*m+2)}):
            proof = proofs[idx]
            total = 0
            for name, mult in proof[1:]:
                if name not in cache:
                    value = sum(x*y for x, y in zip(read_row(s, cols, None, name), counts) if y)
                    if (name[0] == 'M' and value != 0) or value < 0:
                        raise ArithmeticError(f'row {name} is {value} on a code')
                    cache[name] = value
                total += mult*cache[name]
            if total != proof[0]*self.direct[idx]:
                raise ArithmeticError('identity does not reproduce the coefficient')
            tested += 1
        return tested

    # -- the case analysis ----------------------------------------------------
    def run(self):
        if self.root_kind != 's1':
            return 'root in a block'
        layout = ','.join(self.others) or '-'
        if not self.follow_all and layout not in self.nodes:
            return 'layout has no tree'
        info = self.nodes.get(layout, {})
        base = ('s1',)+merged(self.others)
        if not self.through:
            groups, sub = self.tail(base[1:], ())
            used = {j for g in groups for j in g} | {self.root}
            rest = tuple(j for j in range(codes.N) if j not in used)
            off = [x for x in self.sixes if all(not x[j] for j in used)]
            if self.follow_all or (base, ('no6',)) in info:
                self.leaf('none', base, ('no6',), [(self.root,), ()]+groups+[rest], sub)
            elif off:
                w = off[0]
                six = tuple(j for j in range(codes.N) if w[j])
                rest = tuple(j for j in rest if j not in six)
                self.leaf('none, word off the root', base+('w6',), ('no6',),
                          [(self.root,), ()]+groups+[six, rest], sub+[w])
            else:
                self.leaf('none, no word', base, ('no6', 'free6'), [(self.root,), ()]+groups+[rest], sub)
            return 'none'
        met = {}
        for x in self.through:
            pat = tuple(sorted((k, sum(1 for j in s if x[j])) for k, s, _ in self.blocks
                               if any(x[j] for j in s)))
            met.setdefault(pat, x)
        if set(met) == {()}:
            x = met[()]
            five = tuple(j for j in range(codes.N) if x[j] and j != self.root)
            self.walk(('w6',)+merged(self.others), [x], [(self.root,), five], (), bool(self.others), 0)
            return 'free'
        for pat, x in met.items():
            if not pat:
                continue
            if any(k not in HITS or h not in HITS[k] for k, h in pat):
                raise ArithmeticError(f'word meets blocks in an unlisted pattern {pat}')
            if pat not in patterns(self.others):
                raise ArithmeticError(f'pattern {pat} is not in the list')
            marks, _ = pattern_node(self.others, pat)
            groups, rows, used = [(self.root,)], [x], []
            pool = [(k, s, u) for k, s, u in self.blocks if any(x[j] for j in s)]
            for kind, h in pat:
                i = next(i for i, (k, s, u) in enumerate(pool)
                         if k == kind and sum(1 for j in s if x[j]) == h)
                k, s, u = pool.pop(i)
                groups.append(s)
                rows += u
                used.append(s)
            inside = {j for g in groups for j in g}
            groups.append(tuple(j for j in range(codes.N) if x[j] and j not in inside))
            # The marked design must have the coset profiles of the normal form.
            sites = [j for g in groups for j in g]
            dims = tuple(len(g) for g in groups)
            got = profiles_of(dims, [tuple(r[j] for j in sites) for r in rows])[1]
            if got != profiles(marks[0])[1] or dims != design(marks[0])[0]:
                raise ArithmeticError(f'design {marks[0]} differs from its normal form')
            self.walk(marks, rows, groups, tuple(used), False, 0)
        return 'patterns'

    def leaf(self, case, marks, exclude, groups, sub):
        s, cols, counts, missing = self.count(marks, exclude, groups, sub)
        if missing:
            raise ArithmeticError(f'DROPPED COLUMN OCCURS at {marks} {exclude}: {sorted(missing[0])[:5]}')
        rows = self.rows_ok(s, cols, counts)
        tested = self.certificate(marks, exclude, s, cols, counts)
        self.visited.append(dict(node=marks, exclude=len(exclude), leaf=True, case=case, dim=s.dim,
                                 cosets=sum(counts), rows=rows, identities=tested))

    def walk(self, marks, rows, groups, used, free, depth):
        tail_groups, tail_sub = self.tail(marks[1:], used)
        inside = {j for g in groups+tail_groups for j in g}
        rest = tuple(j for j in range(codes.N) if j not in inside)
        all_groups = groups+tail_groups+[rest]
        sub = rows+tail_sub
        s, cols, counts, missing = self.count(marks, (), all_groups, sub)
        if missing:
            raise ArithmeticError(f'COSET TYPE NOT IN SYSTEM at {marks}: {sorted(missing[0])[:5]}')
        present = sorted({a for i, c in enumerate(counts) if c and not s.unit[i]
                          for a, v in cols[i] if v and a[0] and sum(a) == 6})
        ng = len(groups)
        if free and any(any(a[ng:-1]) for a in present):
            raise ArithmeticError('a word meets a block in the free case')
        layout = ','.join(self.others) or '-'
        if self.follow_all:
            exclude = tuple(tname(a)+'!' for a in present) if depth < 2 else None
        else:
            exclude = self.nodes[layout].get(marks)
            if exclude is None:
                raise ArithmeticError(f'node {marks} is not in the tree of layout {layout}')
        hit = [a for a in present if exclude is not None and tname(a)+'!' in exclude]
        if not hit:
            if exclude is None:
                self.visited.append(dict(node=marks, depth=depth, stopped=True))
                return
            if self.follow_all:
                rows_used = self.rows_ok(s, cols, counts)
                self.visited.append(dict(node=marks, depth=depth, leaf=True, dim=s.dim, rows=rows_used))
                return
            self.leaf('tree leaf', marks, exclude, all_groups, sub)
            self.visited[-1]['depth'] = depth
            return
        rows_used = self.rows_ok(s, cols, counts)
        self.visited.append(dict(node=marks, depth=depth, leaf=False, dim=s.dim, rows=rows_used,
                                 present=[tname(a) for a in present], hit=[tname(a) for a in hit]))
        masks = [g for g in all_groups]
        span_rank = codes.rank(sub)
        followed = {}
        for a in hit:
            zs = [z for z in self.through
                  if tuple(sum(1 for j in g if z[j]) for g in masks) == a
                  and codes.rank(sub+[z]) > span_rank]
            if not zs:
                raise ArithmeticError(f'type {a} is present but no word was found')
            kids, _ = children(marks, a, profiles_of)
            table = {}
            for kid in kids:
                table[(design(kid[0])[0], tuple(tuple(sorted(c.items())) for c in profiles(kid[0])[1]),
                       kid[1:])] = kid
            for z in zs[:4]:
                met = [(k, s2, u) for k, s2, u in self.blocks if s2 not in used and any(z[j] for j in s2)]
                child_rows = rows+[r for _, _, u in met for r in u]+[z]
                support = [self.root]+sorted({j for r in child_rows for j in range(codes.N) if r[j]}-{self.root})
                dims, new_rows, order = regroup_order([tuple(r[j] for j in support) for r in child_rows])
                got = tuple(tuple(sorted(c.items())) for c in profiles_of(dims, new_rows)[1])
                left = Counter(self.others)
                left.subtract(Counter(k for s2 in list(used)+[s2 for _, s2, _ in met]
                                      for k, s3, _ in self.blocks if s3 == s2))
                kid = table.get((dims, got, merged(left.elements())))
                if kid is None:
                    raise ArithmeticError(f'CHILD NOT PREDICTED at {marks}, type {a}: dims {dims}')
                if kid not in followed:
                    cuts = [sum(dims[:i]) for i in range(len(dims)+1)]
                    child_groups = [tuple(support[order[i]] for i in range(x, y)) for x, y in zip(cuts, cuts[1:])]
                    followed[kid] = (child_rows, child_groups, tuple(used)+tuple(s2 for _, s2, _ in met))
        for kid, (child_rows, child_groups, child_used) in followed.items():
            self.walk(kid, child_rows, child_groups, child_used, free, depth+1)


def load_nodes():
    """Layout -> {marks: exclusions} and {(marks, exclusions) for the none cases}.

    A layout run in pieces (tree27_v3) replaces its unfinished single run (tree27).
    Layouts with an unfinished piece are left out.
    """
    rows = {}
    pieces = sorted(glob.glob(str(HERE/'tree27_v3'/'*.jsonl')))
    redone = {Path(f).name.split('__')[0] for f in pieces}
    for f in sorted(glob.glob(str(HERE/'tree27'/'*.jsonl'))):
        if Path(f).stem not in redone:
            rows[Path(f).stem] = [[json.loads(line) for line in open(f)]]
    for f in pieces:
        rows.setdefault(Path(f).name.split('__')[0], []).append([json.loads(line) for line in open(f)])
    out = {}
    for name, parts in rows.items():
        if name in redone:
            others = tuple(name.split('_'))
            have = {Path(f).stem.split('__')[1] for f in pieces if Path(f).name.split('__')[0] == name}
            if have != set(all_pieces(27, others)):
                continue
        if not all(any(r.get('complete') for r in part) for part in parts):
            continue
        table = {}
        for r in (r for part in parts for r in part):
            if r.get('ok') and 'system' in r:
                marks, exclude = tuple(r['system']['marks']), tuple(r['system']['exclude'])
                if r.get('case') == 'direct':
                    table = None
                    break
                if 'node' in r:
                    if table.get(marks, exclude) != exclude:
                        raise ArithmeticError(f'two different systems for node {marks}')
                    table[marks] = exclude
                else:
                    table[(marks, exclude)] = True
        if table:
            out[name.replace('_', ',')] = table
    return out


def recipes(nodes):
    out = []
    for layout, table in sorted(nodes.items()):
        others = tuple(x for x in layout.split(',') if x != '-')
        out.append((layout, ('s1',)+merged(others)))
        out.append((layout, ('s1',)+merged(others)+('w6',)))
        for key in table:
            if isinstance(key[0], str):
                out.append((layout, key))
    return [(layout, marks) for layout, marks in out if sites_needed(marks) <= 28]


def small_tops(n):
    out = []
    for others in [(), ('d4',), ('e5',), ('d6',), ('d4', 'd4'), ('d4', 'e5'), ('d4', 'd6'), ('e7',), ('d8',),
                   ('e5', 'e5'), ('d6', 'd6'), ('d4', 'd4', 'd4'), ('d4', 'e7'), ('d4', 'd8'), ('d10',)]:
        sites = sum(map(block_size, others))
        layout = ','.join(others) or '-'
        if 6+sites <= n+1:
            out.append((layout, ('w6',)+merged(others)))
        for pat in patterns(others):
            marks, needed = pattern_node(others, pat)
            if needed <= n+1:
                out.append((layout, marks))
    return out


def small_recipes(n, tops, rng):
    """Each top node, then children of it for a few word types, then a few grandchildren."""
    import fastprofiles
    for layout, marks in tops:
        yield layout, marks
        level = [marks]
        for depth in range(2):
            nxt = []
            for node in level[:3]:
                s = system(n, node, 6)
                types = sorted({a for j, col in enumerate(expand(s)) if not s.unit[j]
                                for a, v in col if v and a[0] and sum(a) == 6})
                rng.shuffle(types)
                for a in types[:4]:
                    try:
                        kids, _ = children(node, a, fastprofiles.profiles_of)
                    except ValueError:
                        continue
                    for kid in kids:
                        if sum(design(kid[0])[0])+sum(block_size(b) for b in kid[1:]) <= n+1:
                            nxt.append(kid)
                            yield layout, kid
            rng.shuffle(nxt)
            level = nxt


def main(n, seed, worker, workers, rounds, dest, follow_all):
    codes.setup(n+1)
    nodes = {} if follow_all else load_nodes()
    with open(dest, 'a') as f:
        def log(row):
            f.write(json.dumps(row)+'\n')
            f.flush()
        for r in range(rounds):
            if follow_all:
                todo = small_recipes(n, small_tops(n)[worker::workers], random.Random(seed+31*r+worker))
            else:
                todo = recipes(nodes)
                only = os.environ.get('TREE_TEST_LAYOUTS')     # e.g. d4,d4,d4,d4;-
                if only:
                    todo = [t for t in todo if t[0] in only.split(';')]
                todo = todo[worker::workers]
            for i, (layout, marks) in enumerate(todo):
                rng = random.Random(1000003*seed+7919*r+104729*worker+i)
                t = time.time()
                try:
                    basis = codes.complete(plant(marks, rng), rng)
                    w = Walker(n, basis, 0, log, nodes, follow_all, rng)
                    outcome = w.run()
                except codes.Skip as e:
                    log(dict(planted=marks, skip=str(e)))
                    continue
                except ArithmeticError as e:
                    log(dict(planted=marks, FAILED=str(e), layout=layout))
                    continue
                log(dict(planted=marks, layout=[w.root_kind, list(w.others)], outcome=outcome,
                         visited=w.visited, least=str(min(w.direct)), seconds=round(time.time()-t, 1)))


if __name__ == '__main__':
    main(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]),
         sys.argv[6], len(sys.argv) > 7 and sys.argv[7] == 'all')
