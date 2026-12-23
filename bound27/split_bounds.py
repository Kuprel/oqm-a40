"""Integer rows for the marked-coordinate Hermitian code bound.

All indices refer to physical coordinates, including the extra output.
Local columns count words in cosets of the indicated subcode.
"""
from collections import Counter
from functools import lru_cache
from itertools import product, combinations_with_replacement
from math import comb, prod


@lru_cache(None)
def kraw(n, j, w, q):
    return sum((-1)**a * (q-1)**(j-a) * comb(w, a) * comb(n-w, j-a)
               for a in range(j+1))


def paired(size, mark):
    """Cosets for k pairs. d is the common pair sum, h the sum of first entries."""
    out = []
    for d in (0, 1):
        p = Counter({(0, 0, 0): 1})
        for j in range(size // 2):
            nxt = Counter()
            for (a, b, h), mult in p.items():
                for x in range(4):
                    hit = int(j == 0 and mark and x != 0)
                    nxt[a + hit, b + (x != 0) + (x != d) - hit, h ^ x] += mult
            p = nxt
        for u in range(4):
            col = {(a, b): v for (a, b, h), v in p.items() if h == u}
            if col not in out:
                out.append(col)
    return out


def exceptional(size, mark):
    """E5 or E7. The three nonzero cosets have identical enumerators."""
    weights = {5: {0: 1, 4: 15}, 7: {0: 1, 4: 21, 6: 42}}[size]
    u = {}
    for w, m in weights.items():
        hit = mark * w * m // size
        if hit:
            u[1, w-1] = hit
        if m > hit:
            u[0, w] = m-hit
    v = {}
    for a in range(mark+1):
        for b in range(size-mark+1):
            dual, r = divmod(sum(kraw(mark, a, i, 4) * kraw(size-mark, b, j, 4) * z
                                 for (i, j), z in u.items()), sum(weights.values()))
            if r:
                raise ArithmeticError('dual is not integral')
            m, r = divmod(dual - u.get((a, b), 0), 3)
            if r or m < 0:
                raise ArithmeticError('invalid coset')
            if m:
                v[a, b] = m
    return [u, v]


def line(size, mark):
    """Translate by an all-one word. Orthogonality fixes the four parities."""
    out = []
    for h in combinations_with_replacement(range(size+1), 4):
        if sum(h) != size or any((x-h[0]) % 2 for x in h):
            continue
        if not mark:
            out.append(Counter((0, size-x) for x in h))
        else:
            for u in sorted(set(h) - {0}):
                rest = list(h)
                rest.remove(u)
                out.append(Counter([(0, size-u)]+[(1, size-x-1) for x in rest]))
    return out


@lru_cache(None)
def local(block, mark):
    if block[0] in ('c','p','z'):
        from designs import profiles
        if not mark:
            raise ValueError(block)
        return profiles(block)
    kind, size = block[0], int(block[1:])
    if kind in ('r','u','v'):
        tag = {'r':'d4','u':'d6','v':'e5'}[kind]
        unit = block_size(tag)
        if mark or size % unit:
            raise ValueError(block)
        part = local(tag, 0)[1]
        cols = []
        for ids in combinations_with_replacement(range(len(part)), size//unit):
            v = Counter({(0,): 1})
            for t in ids:
                z = Counter()
                for (a,), x in v.items():
                    for (b,), y in part[t].items():
                        z[a+b,] += x*y
                v = z
            cols.append(v)
        return (size,), cols
    if kind == 'd':
        cols = paired(size, mark)
    elif kind == 'e':
        cols = exceptional(size, mark)
    elif kind == 'w':
        cols = line(size, mark)
    elif kind == 's':
        cols = [{(i, j): 1} for i in range(mark+1) for j in range(size-mark+1)]
    else:
        raise ValueError(block)
    if mark:
        return (1, size-1), cols
    return (size,), [{(b,): v for (a, b), v in col.items()} for col in cols]


def block_size(block):
    if block[0] in ('c','p','z'):
        from designs import design
        return sum(design(block)[0])
    return int(block[1:])


class System:
    def __init__(self, n, marks, minimum=4):
        self.N = n+1
        rest = self.N - sum(map(block_size, marks))
        if rest < 0:
            raise ValueError(marks)
        self.rest = rest
        self.marks = marks
        self.parts = [local(name, int(i == 0)) for i, name in
                      enumerate((*marks, 's'+str(rest)))]
        self.sizes = sum((p[0] for p in self.parts), ())
        self.slots = [list(product(*(range(m+1) for m in dims)))
                      for dims, _ in self.parts]
        self.columns = []
        self.weights = []
        for ids in product(*(range(len(cs)) for _, cs in self.parts)):
            data = [cs[i] for i, (_, cs) in zip(ids, self.parts)]
            least = sum(min(map(sum, cs)) for cs in data)
            if least % 2 or (least and least < minimum):
                continue
            # Every tetrad meeting a marked component is already in that
            # component. A singleton root means that it lies in no tetrad.
            if minimum == 4 and least == 4 and any(ids[:-1]):
                continue
            wt = Counter()
            for term in product(*(c.items() for c in data)):
                root = term[0][0][0]
                w = sum(sum(t) for t, _ in term)
                if w % 2:
                    raise ArithmeticError('mixed parities')
                wt[root, w] += prod(m for _, m in term)
            self.columns.append(ids)
            self.weights.append(wt)
        self.dim = len(self.columns)
        self.unit = self.count(0, 0)
        self.a4 = [int(not any(ids[:-1]) and ids[-1] == 4) for ids in self.columns]
        self._tables = {}

    def count(self, hit, weight):
        return [v[hit, weight] for v in self.weights]

    def coefficient(self, sign, k):
        """Coefficient of x^k (1-x)^(degree-k), scaled by 7^m."""
        m = (self.N-2)//2
        degree = m

        def factor(i, w):
            j = w//2-i
            if j > k:
                return 0
            return (sign if i else 3) * (-1)**j * 7**(m-j) * comb(degree-j, k-j)
        return [sum(factor(i, w)*v for (i, w), v in col.items())
                for col in self.weights]

    def table(self, part, pos, q):
        idx = (part, pos, q)
        if idx not in self._tables:
            dims, cs = self.parts[part]
            def val(t):
                if q == 0:
                    return int(t == pos)
                k = prod(kraw(d, j, i, q) for d, j, i in zip(dims, pos, t))
                # Signed diagonal evaluations at the pure T eigenstates.
                # Add powers over the parts, then correct for odd parts.
                if q == 2:
                    k *= (-3)**((sum(dims)-sum(t))//2)
                return k
            self._tables[idx] = [sum(val(t)*v for t, v in col.items()) for col in cs]
        return self._tables[idx]

    def row(self, pos, q):
        ts = [self.table(i, t, q) for i, t in enumerate(pos)]
        r = [prod(v[j] for v, j in zip(ts, ids)) for ids in self.columns]
        if q == 4:
            orig = [self.table(i, t, 0) for i, t in enumerate(pos)]
            return [a - 2**self.N * prod(v[j] for v, j in zip(orig, ids))
                    for a, ids in zip(r, self.columns)]
        if q == 2:
            if 'correction' not in self._tables:
                odds = [[(sum(d)-sum(next(iter(c)))) % 2 for c in cs]
                        for d, cs in self.parts]
                self._tables['correction'] = [
                    (-1)**(self.N//2) * (-3)**(sum(v[j] for v, j in zip(odds, ids))//2)
                    for ids in self.columns]
            return [a*b for a, b in zip(r, self._tables['correction'])]
        raise ValueError(q)

    def positions(self, q):
        for pos in product(*self.slots):
            w = sum(map(sum, pos))
            if q == 2 and (w > self.N//2 or (self.N-2*w) % 3):
                continue
            yield pos
