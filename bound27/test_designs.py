"""Checks behind the normal forms used in designs.py and tree.py.

For each block type B:
  1. The generators in designs.BLOCK give the same coset profiles as the
     block of that name in split_bounds, so they describe the same code.
  2. The least weights of the nonzero cosets of B in its dual, as far as
     five, are the numbers listed in tree.HITS. A weight-six word through a
     singleton root has least weight in its coset on every block, so it meets
     B in none or one of those numbers of sites.
  3. Symmetries of B (site permutations with a scaling of each site) carry
     the normal form in designs.REPS to every least-weight vector with that
     many nonzero entries. For D4, E5 and D6 all symmetries are found by
     brute force; for E7, D8 and D10 a few explicit ones are used, each
     checked to preserve B.
"""
from itertools import permutations, product
import unittest

from designs import BLOCK, MUL, REPS, orthogonal, plus, profiles_of
from split_bounds import local
from tree import DIGIT, HITS


def span(rows):
    n = len(rows[0])
    out = {(0,)*n}
    for r in rows:
        out = {plus(t, tuple(MUL[b][u] for u in r)) for t in out for b in range(4)}
    return out


def weight(v):
    return sum(1 for a in v if a)


def act(sym, v):
    perm, scale = sym
    w = [0]*len(v)
    for i, a in enumerate(v):
        w[perm[i]] = MUL[scale[i]][a]
    return tuple(w)


def all_symmetries(code):
    n = len(next(iter(code)))
    gens = [w for w in code if weight(w)]
    return [(perm, scale) for perm in permutations(range(n))
            for scale in product((1, 2, 3), repeat=n)
            if all(act((perm, scale), g) in code for g in gens)]


def some_symmetries(kind):
    n = len(BLOCK[kind][0])
    one = (1,)*n
    out = [(tuple(range(n)), (2,)*n)]                       # a common scaling
    if kind == '7':
        # Linear maps of the three bits that label the sites.
        def site_map(f):
            return tuple(f(c)-1 for c in range(1, 8))
        out.append((site_map(lambda c: ((c << 1) & 7) | (c >> 2)), one))    # rotate the bits
        out.append((site_map(lambda c: c ^ ((c & 1) << 1)), one))           # add bit 0 to bit 1
    else:
        for j in range(n//2):                               # swap the two sites of a pair
            perm = list(range(n))
            perm[2*j], perm[2*j+1] = perm[2*j+1], perm[2*j]
            out.append((tuple(perm), one))
        for j in range(n//2-1):                             # exchange neighbouring pairs
            perm = list(range(n))
            perm[2*j:2*j+4] = [2*j+2, 2*j+3, 2*j, 2*j+1]
            out.append((tuple(perm), one))
    return out


class NormalForms(unittest.TestCase):
    def check(self, name, brute):
        kind = DIGIT[name]
        rows = BLOCK[kind]
        n = len(rows[0])
        code = span(rows)
        self.assertEqual(len(code), 4**len(rows))
        # 1. the same code as the block the systems use
        want = sorted(tuple(sorted(c.items())) for c in local(name, 0)[1])
        got = sorted(tuple(sorted(c.items())) for c in profiles_of((n,), rows)[1])
        self.assertEqual(want, got, name)
        # 2. least weights of the nonzero cosets
        dual = {v for v in product(range(4), repeat=n) if all(orthogonal(r, v) for r in rows)}
        self.assertEqual(len(dual)*len(code), 4**n)
        self.assertTrue(code <= dual)
        least = {}
        for v in dual:
            if v in code:
                continue
            w = min(weight(plus(v, c)) for c in code)
            if weight(v) == w:
                least.setdefault(w, set()).add(v)
        self.assertEqual(tuple(h for h in sorted(least) if h <= 5), HITS[name])
        # 3. one orbit for each number of sites
        syms = all_symmetries(code) if brute else some_symmetries(kind)
        for s in syms:
            self.assertTrue(all(act(s, g) in code for g in code))
        counts = {}
        for h in HITS[name]:
            rep = REPS[kind, h]
            self.assertIn(rep, least[h])
            orbit, frontier = {rep}, [rep]
            while frontier:
                v = frontier.pop()
                for s in syms:
                    w = act(s, v)
                    if w not in orbit:
                        orbit.add(w)
                        frontier.append(w)
            self.assertEqual(orbit, least[h], (name, h))
            counts[h] = len(orbit)
        print(name, 'symmetries used', len(syms), 'least-weight vectors by sites met', counts,
              'other least weights', [h for h in sorted(least) if h > 5])

    def test_d4(self):
        self.check('d4', True)

    def test_e5(self):
        self.check('e5', True)

    def test_d6(self):
        self.check('d6', True)

    def test_e7(self):
        self.check('e7', False)

    def test_d8(self):
        self.check('d8', False)

    def test_d10(self):
        self.check('d10', False)


if __name__ == '__main__':
    unittest.main(verbosity=1)
