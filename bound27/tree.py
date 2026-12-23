"""Sub-cases made by adding one more weight-six word through the root.

Standard library only: the replay uses this module to recompute every child
of every node, so that the case trees are checked and not trusted.

A node is a tuple of marks. The first mark is a design: explicit rows on a
few sites, the first of which is the root, with the sites sorted into groups.
The other marks are the tetrad blocks the design does not touch. A word type
is the list of weights of a word on the groups of the node's system: the
design's groups, then the other marks, then all remaining sites.

children(marks, type) lists the designs obtained by adding a word z of that
type which is outside the design. Normalizations, each a change of the code
by permuting sites or rescaling single sites, none of which changes any
quantity the systems use:

  * z is 1 at the root (rescale z).
  * On sites outside every marked group z is 1 (rescale those sites, which
    lie in no tetrad and on which the design vanishes).
  * On a block the design does not touch, z is zero or has least weight in
    its coset of the block, since otherwise adding a block word would give a
    word through the root of weight below six. The block's own symmetries
    carry any such vector to the listed normal form (test_designs.py).
  * On the design's own sites every position and value is tried.

A placement is dropped only if the span would contain a word of weight below
six that is not in the tetrad blocks, which no code in the layout allows.

The sites of a child are regrouped by colour refinement: the coarsest
partition, root apart, in which sites of one group lie in the same numbers of
words of each support pattern. Any partition gives valid systems; this one
keeps them small.
"""
from collections import Counter
from itertools import combinations, product
import hashlib
import json
import os
from pathlib import Path

from designs import BLOCK, MUL, REPS, design, orthogonal, plus
from split_bounds import block_size

DIGIT = {'d4': '4', 'd6': '6', 'e5': '5', 'e7': '7', 'd8': '8', 'd10': 'A'}
# Numbers of sites (at most five) in which a weight-six word through a
# singleton root can meet a block: least weights of the nonzero cosets.
HITS = {'d4': (2, 3), 'd6': (2, 3, 4), 'e5': (3,), 'e7': (3,), 'd8': (2, 4, 5), 'd10': (2, 5)}
MERGE = {'d4': 'r', 'd6': 'u', 'e5': 'v'}
KIND = {v: k for k, v in MERGE.items()}
INV = (0, 1, 3, 2)
AUTO = Path(__file__).with_name('auto_designs')


def merged(blocks):
    out = []
    for kind, k in sorted(Counter(blocks).items(), key=lambda t: (block_size(t[0]), t[0])):
        if k > 1 and kind in MERGE:
            out.append(MERGE[kind]+str(k*block_size(kind)))
        else:
            out += [kind]*k
    return tuple(out)


def unmerged(marks):
    out = Counter()
    for name in marks:
        if name[0] in KIND:
            kind = KIND[name[0]]
            out[kind] += block_size(name)//block_size(kind)
        else:
            out[name] += 1
    return out


def patterns(others):
    """Ways one weight-six word through the root can meet the blocks: lists of (block, sites)."""
    avail = Counter(others)
    items = sorted((k, h) for k in avail for h in HITS[k])
    out = set()

    def rec(i, chosen, total):
        if chosen:
            out.add(tuple(chosen))
        for j in range(i, len(items)):
            k, h = items[j]
            if total+h <= 5 and sum(1 for c in chosen if c[0] == k) < avail[k]:
                rec(j, chosen+[(k, h)], total+h)
    rec(0, [], 0)
    return sorted(out)


def pattern_node(others, pat):
    """Marks of the node for a word meeting blocks in the pattern, and the sites it needs."""
    left = Counter(others)
    left.subtract(Counter(k for k, _ in pat))
    name = 'c'+''.join(DIGIT[k] for k, _ in pat)+'_'+''.join(str(h) for _, h in pat)
    sites = 1+sum(map(block_size, others))+5-sum(h for _, h in pat)
    return (name,)+merged(left.elements()), sites


def tname(a):
    return 't'+'.'.join(map(str, a))


def root_design(mark):
    """Group sizes and rows of the first mark, which contains the root."""
    if mark == 's1':
        return (1,), []
    if mark == 'w6':
        return (1, 5), [(1,)*6]
    return design(mark)


def scale(c, v):
    return tuple(MUL[c][a] for a in v)


def span(rows, n):
    out = [(0,)*n]
    for r in rows:
        out = [plus(t, scale(b, r)) for t in out for b in range(4)]
    return out


def reduced(rows):
    """Reduced echelon form: the same for any rows with the same span."""
    rows = [list(r) for r in rows]
    n = len(rows[0])
    lead = 0
    for col in range(n):
        piv = next((i for i in range(lead, len(rows)) if rows[i][col]), None)
        if piv is None:
            continue
        rows[lead], rows[piv] = rows[piv], rows[lead]
        inv = INV[rows[lead][col]]
        rows[lead] = [MUL[inv][a] for a in rows[lead]]
        for i in range(len(rows)):
            if i != lead and rows[i][col]:
                c = rows[i][col]
                rows[i] = [a ^ MUL[c][b] for a, b in zip(rows[i], rows[lead])]
        lead += 1
        if lead == len(rows):
            break
    return tuple(tuple(r) for r in rows[:lead])


def regroup_order(rows):
    """Sort the sites into groups by colour refinement. Returns (dims, rows, order)."""
    n = len(rows[0])
    supports = Counter(tuple(i for i, a in enumerate(w) if a) for w in span(rows, n))
    del supports[()]
    colour = [0]+[1]*(n-1)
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
            colour = new
            break
        colour = new
    order = sorted(range(n), key=lambda i: (colour[i], i))
    if order[0] != 0:
        raise ArithmeticError('root moved')
    dims = tuple(Counter(colour[i] for i in order)[c] for c in sorted(set(colour)))
    return dims, [tuple(r[i] for i in order) for r in rows], order


def regroup(rows):
    return regroup_order(rows)[:2]


def block_splits(kind, count, weight):
    """Ways a word can put the given weight on up to count blocks of one kind."""
    out = set()

    def rec(left, chosen):
        if left == 0:
            out.add(tuple(sorted(chosen)))
            return
        if len(chosen) == count:
            return
        for h in HITS[kind]:
            if h <= left:
                rec(left-h, chosen+[h])
    rec(weight, [])
    return sorted(out)


def placements(marks, tau):
    """Every normalized word z of type tau: (rows with z last, block rows, blocks left)."""
    dims, rows = root_design(marks[0])
    base = sum(dims)
    ngroups = len(dims)
    others = marks[1:]
    if len(tau) != ngroups+len(others)+1 or tau[0] != 1 or sum(tau) != 6:
        raise ValueError('bad word type')
    cuts = [sum(dims[:i]) for i in range(ngroups+1)]
    per_group = []
    for g in range(ngroups):
        opts = []
        for pos in combinations(range(cuts[g], cuts[g+1]), tau[g]):
            for vals in product((1, 2, 3), repeat=len(pos)):
                opts.append(tuple(zip(pos, vals)))
        per_group.append(opts)
    other_opts = []
    for name, w in zip(others, tau[ngroups:-1]):
        (kind, count), = unmerged((name,)).items()
        if w and kind not in HITS:
            raise ValueError('no normal forms for '+kind)
        other_opts.append([(kind, hits) for hits in block_splits(kind, count, w)] if w else [(kind, ())])
    fresh = tau[-1]
    own_blocks = [r for r in rows if sum(1 for a in r if a) == 4]
    for choice in product(*per_group):
        entries = dict(e for part in choice for e in part)
        if entries.get(0) != 1:
            continue
        for meet in product(*other_opts):
            used = [(kind, h) for kind, hits in meet for h in hits]
            sizes = [block_size(k) for k, _ in used]
            total = base+sum(sizes)+fresh
            z = [0]*total
            for i, v in entries.items():
                z[i] = v
            new_rows = [tuple(r)+(0,)*(total-base) for r in rows]
            block_rows = [tuple(r)+(0,)*(total-base) for r in own_blocks]
            start = base
            for (kind, h), size in zip(used, sizes):
                z[start:start+size] = REPS[DIGIT[kind], h]
                for g in BLOCK[DIGIT[kind]]:
                    w = [0]*total
                    w[start:start+size] = g
                    new_rows.append(tuple(w))
                    block_rows.append(tuple(w))
                start += size
            for i in range(start, total):
                z[i] = 1
            z = tuple(z)
            if not all(orthogonal(r, z) for r in new_rows):
                continue
            left = Counter()
            for name in others:
                left.update(unmerged((name,)))
            left.subtract(Counter(k for k, _ in used))
            yield new_rows+[z], block_rows, tuple(sorted(left.elements()))


def consistent(rows, block_rows):
    """Independent rows, and no word lighter than six outside the tetrad blocks."""
    n = len(rows[0])
    words = span(rows, n)
    if len(set(words)) != 4**len(rows):
        return False
    inside = set(span(block_rows, n))
    return all(sum(1 for a in w if a) >= 6 or w in inside for w in words)


def register(dims, rows):
    """Store a design under a name fixed by its content and return the name."""
    text = json.dumps([list(dims), [list(r) for r in rows]])
    name = 'z'+hashlib.sha1(text.encode()).hexdigest()[:12]
    AUTO.mkdir(exist_ok=True)
    f = AUTO/(name+'.json')
    if not f.exists():
        tmp = f.with_suffix('.tmp%d' % os.getpid())
        tmp.write_text(text)
        tmp.replace(f)
    elif f.read_text() != text:
        # The name is a hash of the content, so this means the file was altered.
        raise ArithmeticError(f'stored design {name} does not match its name')
    return name


def subspaces(marks, tau):
    """The distinct spans of design and z, regrouped: {(dims, rows, left)}, and the number of placements."""
    out = {}
    count = 0
    for rows, block_rows, left in placements(marks, tau):
        if not consistent(rows, block_rows):
            continue
        count += 1
        key = (reduced(rows), left)
        if key not in out:
            # Generators: the tetrad rows first, so that they stay recognizable.
            out[key] = (rows, left)
    result = []
    for rows, left in out.values():
        dims, new = regroup(rows)
        result.append((dims, new, left))
    return result, count


def children(marks, tau, profiles_of):
    """Marks of the child nodes, one for each distinct list of coset profiles."""
    found, count = subspaces(marks, tau)
    out = {}
    for dims, rows, left in found:
        _, cols = profiles_of(dims, rows)
        key = (dims, left, frozenset(tuple(sorted(c.items())) for c in cols))
        if key not in out or (rows, ) < (out[key][1], ):
            out[key] = (dims, rows, left)
    return sorted((register(dims, rows),)+merged(left) for dims, rows, left in out.values()), count
