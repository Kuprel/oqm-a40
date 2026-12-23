"""Independent finite checks for the local cosets and a boundary example."""
import unittest
from collections import Counter
from functools import reduce
from itertools import product
from operator import xor

from coverage import cases
from split_bounds import local


def mul(a, b):
    if a*b == 0:
        return 0
    return 1 + (a+b-2) % 3


def dot(x, y):
    return reduce(xor, (mul(mul(a, a), b) for a, b in zip(x, y)))


def add(x, y):
    return tuple(a ^ b for a, b in zip(x, y))


def span(rows):
    words = {tuple(0 for _ in rows[0])}
    for row in rows:
        words = {add(word, tuple(mul(t, a) for a in row))
                 for word in words for t in range(4)}
    return words


def cosets(rows):
    subspace = span(rows)
    rest = {x for x in product(range(4), repeat=len(rows[0]))
            if all(dot(x, y) == 0 for y in rows)}
    while rest:
        w = min(rest)
        coset = {add(v, w) for v in subspace}
        if not coset <= rest:
            raise ArithmeticError('subcode is not isotropic')
        rest -= coset
        yield coset


def profile(words, mark=None):
    c = Counter()
    for w in words:
        wt = sum(x != 0 for x in w)
        if mark is None:
            c[wt,] += 1
        else:
            i = int(w[mark] != 0)
            c[i, wt-i] += 1
    return c


def key(col):
    return tuple(sorted(col.items()))


def fourier_pairs(k, marked):
    """Invert the four binary characters on the sum of the first entries."""
    def chi(u, x):
        return -1 if (u & x) in (1, 2) else 1
    for d, h in product(range(4), repeat=2):
        combined = Counter()
        for u in range(4):
            p = Counter({(0, 0): chi(u, h)})
            for j in range(k):
                q = Counter()
                for (a, b), mult in p.items():
                    for x in range(4):
                        i = int(marked and j == 0 and x != 0)
                        q[a+i, b+(x != 0)+(x != d)-i] += mult * chi(u, x)
                p = q
            combined.update(p)
        if any(v % 4 or v < 0 for v in combined.values()):
            raise ArithmeticError('invalid Fourier coefficient')
        yield {(a, b) if marked else (b,): v//4
               for (a, b), v in combined.items() if v}


E5 = [[1, 1, 1, 1, 0], [0, 1, 2, 3, 1]]
E7 = [[(x >> j) & 1 for x in range(1, 8)] for j in range(3)]


class LocalChecks(unittest.TestCase):
    def test_cosets(self):
        for name, rows in [('e5', E5), ('e7', E7), ('w6', [[1]*6]),
                           ('d4', [[1]*4]),
                           ('d6', [[1, 1, 1, 1, 0, 0], [0, 0, 1, 1, 1, 1]])]:
            blocks = list(cosets(rows))
            for mark in [None]+list(range(len(rows[0]))):
                expected = {key(profile(words, mark)) for words in blocks}
                got = {key(v) for v in local(name, int(mark is not None))[1]}
                self.assertEqual(expected, got, (name, mark))

    def test_all_paired_lengths(self):
        for k, mark in product(range(2, 14), (0, 1)):
            cols = local('d'+str(2*k), mark)[1]
            self.assertEqual({key(c) for c in cols},
                             {key(c) for c in fourier_pairs(k, mark)})

    def test_merged_pairs(self):
        # Individual D4 cosets are z^0+3z^4, 2z^2+2z^4 and 4z^3.
        for k in range(2, 7):
            polys = local('r'+str(4*k), 0)[1]
            for z in range(4*k+1):
                single = [1+3*z**4, 2*z**2+2*z**4, 4*z**3]
                values = {sum(v*z**j for (j,), v in col.items()) for col in polys}
                expected = {single[0]**a*single[1]**b*single[2]**(k-a-b)
                            for a in range(k+1) for b in range(k+1-a)}
                self.assertEqual(values, expected)

    def test_merged_blocks(self):
        for tag, block, count in [('u','d6',4), ('v','e5',5)]:
            size = int(block[1:])
            for k in range(2, count+1):
                polys = local(tag+str(size*k), 0)[1]
                for z in range(1,size*k+2):
                    values = {sum(v*z**j for (j,),v in col.items()) for col in polys}
                    part = {sum(v*z**j for (j,),v in col.items()) for col in local(block,0)[1]}
                    required = {1}
                    for _ in range(k):
                        required = {a*b for a,b in product(required,part)}
                    self.assertEqual(values, required)

    def test_normal_forms(self):
        # All coset minima of a marked block are equivalent to these vectors
        # under addition of the block subcode and coordinate symmetries.
        from itertools import permutations
        from short_spans import design
        for size,rows,weights in [(4,[[1]*4],(2,3)),
                                  (6,[[1,1,1,1,0,0],[1,1,0,0,1,1]],(2,3,4))]:
            sub=span(rows)
            maps=[p for p in permutations(range(size))
                  if all(tuple(r[j] for j in p) in sub for r in rows)]
            allowed={min(sub)}
            for b in weights:
                x=design('c'+str(size)+'_'+str(b))[1][0][1:1+size]
                for p in maps:
                    for k in (1,2,3):
                        allowed.add(tuple(mul(k,x[j]) for j in p))
            for coset in cosets(rows):
                minimum=min(len(w)-w.count(0) for w in coset)
                self.assertTrue(allowed.intersection(coset))
                self.assertIn(minimum,(0,)+weights)
                self.assertEqual({size-w.count(0) for w in allowed.intersection(coset)},
                                 {minimum})

    def test_short_spans(self):
        # Work in the full space. Pack each field symbol in two bits, test
        # orthogonality by masks, and enumerate the quotient by orbit removal.
        from short_spans import design
        wt = getattr(int, "bit_count", lambda x: bin(x).count("1"))
        for name in ('p10','c4_2','c4_3','c44_22','c44_23','c6_2','c6_3','c6_4'):
            dims,rows = design(name)
            n=sum(dims)
            def pack(x):
                return sum(a << (2*j) for j,a in enumerate(x))
            generators = [pack(tuple(mul(k,x) for x in row)) for row in rows for k in (1,2)]
            # Vanishing of both binary parities is equivalent to Hermitian
            # orthogonality. Multiplication by two runs over a binary basis.
            low = (4**n-1)//3
            masks = [((g & low)<<1) | ((g>>1) & low) for g in generators]
            words = {w for w in range(4**n) if all(wt(w&m)%2==0 for m in masks)}
            sub = {pack(w) for w in span(rows)}
            self.assertEqual(len(sub),4**len(rows))
            self.assertTrue(sub<=words)
            group_masks=[]
            j=0
            for size in dims:
                group_masks.append(((4**size-1)//3) << (2*j))
                j+=size
            def profile_of(x):
                live=(x | (x>>1)) & low
                return tuple(wt(live&m) for m in group_masks)
            expected=set()
            while words:
                w=next(iter(words))
                orbit={w^x for x in sub}
                self.assertTrue(orbit<=words)
                words-=orbit
                expected.add(key(Counter(map(profile_of,orbit))))
            shape,cols=local(name,1)
            self.assertEqual(dims,shape)
            self.assertEqual({key(c) for c in cols},expected,name)

    def test_five_qubit_boundary(self):
        u, z, *_ = cosets(E5)
        extra = list(min(z)) + [1]
        code = span([r+[0] for r in E5]+[extra])
        self.assertEqual(len(u), 16)
        self.assertEqual(len(code), 64)
        for i in range(6):
            self.assertEqual(profile(code, i),
                             {(0, 0): 1, (0, 4): 15, (1, 3): 30, (1, 5): 18})
        self.assertEqual(3*(7**2+15), 30*7-18)

    def test_layout_count(self):
        # Coefficients of the product of geometric series for unmarked blocks.
        for size in range(12, 27, 2):
            sizes = [1, 5, 7]+list(range(4, size+1, 2))
            counts = [1]+[0]*size
            for s in sizes:
                for j in range(s, size+1):
                    counts[j] += counts[j-s]
            expected = sum(counts[size-s] for s in sizes) + (2 if size == 24 else 0)
            layouts = list(cases(size-1))
            self.assertEqual(len(set(layouts)), expected)
            self.assertEqual(len(layouts), expected)


if __name__ == '__main__':
    unittest.main()
