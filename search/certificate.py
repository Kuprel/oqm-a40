#!/usr/bin/env python3
"""Compile a graph-basis pair, then check the actual inverse decoder exactly."""
import argparse
from dataclasses import dataclass, astuple
from itertools import product
import json
from math import sqrt
from pathlib import Path


@dataclass(frozen=True)
class Q:
    """a + b sqrt(7). Floats are for display only."""
    a: int = 0
    b: int = 0

    def __add__(self, other):
        return Q(self.a + other.a, self.b + other.b)

    def __sub__(self, other):
        return Q(self.a - other.a, self.b - other.b)

    def __neg__(self):
        return Q(-self.a, -self.b)

    def __mul__(self, other):
        if type(other) is int:
            return Q(self.a * other, self.b * other)
        return Q(self.a*other.a + 7*self.b*other.b, self.a*other.b + self.b*other.a)

    def sgn(self):
        if self.a*self.b < 0:
            return (1 if self.a > 0 else -1) * (1 if self.a**2 > 7*self.b**2 else -1)
        return (self.a + self.b > 0) - (self.a + self.b < 0)

    def __abs__(self):
        return self if self.sgn() >= 0 else -self

    def __lt__(self, other):
        return (self - other).sgn() < 0

    def val(self):
        return self.a + sqrt(7)*self.b


S = Q(0, 1)
wt = getattr(int, "bit_count", lambda x: bin(x).count("1"))


def indices(mask):
    while mask:
        yield (mask & -mask).bit_length() - 1
        mask &= mask-1


def parse(g):
    n = ord(g[0])-63
    if not 1 <= n <= 24 or len(g) != 1+(n*(n-1)//2+5)//6 or any(not 63 <= ord(c) <= 126 for c in g):
        raise ValueError("expected one short graph6 string on 1..24 vertices")
    adj = [0]*n
    t = 0
    for j in range(1, n):
        for i in range(j):
            if ((ord(g[1+t//6])-63) >> (5-t%6)) & 1:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            t += 1
    return adj


def from_profile(profile):
    pair = [0, 0]
    for k, a in enumerate(reversed(profile)):
        pair[k % 2] += a * 7**(k//2)
    return Q(*pair)


def graph_moments(adj, h, l, q):
    """Signed graph Pauli formula for (Mll+Mqq)/2, Re Mql, Im Mql, (Mll-Mqq)/2."""
    n = len(adj)
    rows = [[0]*(n+1) for _ in range(4)]
    v = l ^ q
    x = z = e = 0
    for t in range(1 << n):
        if t:
            j = (t & -t).bit_length()-1
            x ^= 1 << j
            z ^= adj[j]
            e ^= wt(adj[j] & x) & 1
        y = x & z
        r = 2 if wt(x & v) % 2 else 0
        b = e + wt(x & l) + wt(y & h) + wt(y)//2
        rows[3 if r else 0][wt(x | z)] += 1 - 2*(b & 1)
        u = z ^ v
        y = x & u
        f = wt(y) + 2*(e + wt(x & q) + wt(y & h))
        rows[1+(f & 1)][wt(x | u)] += 1 - (f & 2)
    return tuple(map(from_profile, rows))


def gates(adj, h, l, q):
    """Forward gate order, wire 0 is least significant. Postselect wires 1..n-1."""
    n = len(adj)
    for j in indices(h):
        yield "H", j
    for j in range(n):
        for i in indices(adj[j] & ((1 << j)-1)):
            yield "CZ", i, j
    for j in range(n):
        yield "H", j
    for j in indices(l):
        yield "X", j
    p, *others = indices(q ^ l)
    for j in others:
        yield "CX", p, j
    if p:
        yield "CX", 0, p
        yield "CX", p, 0
        yield "CX", 0, p


def align(raw):
    """Find a shortest alignment among words in H,S,X,Z. S = diag(1,i)."""
    for k in range(5):
        for word in product("HSXZ", repeat=k):
            a,b,c = raw[1:]
            for gate in word:
                a,b,c = {"H":(c,-b,a), "S":(-b,a,c), "X":(a,-b,-c), "Z":(-a,-b,c)}[gate]
            if min(a,b,c).sgn() >= 0:
                return [(name,0) for name in word], (raw[0],a,b,c)
    raise ArithmeticError("no output frame")


def turns(forward):
    """Inverse action in the order consumed by A40.circuit, R_P = exp(i pi P/4)."""
    for name, i, *target in reversed(forward):
        xi,zi = (1 << i, 0), (0, 1 << i)
        if name == "H":
            yield from (zi,xi,zi)
        elif name == "S":
            yield zi
        elif name in ("X","Z"):
            yield from [xi if name == "X" else zi]*2
        elif name in ("CX","CZ"):
            j = target[0]
            t = (1 << j, 0) if name == "CX" else (0, 1 << j)
            yield zi
            yield t
            yield from [(t[0], t[1] | zi[1])]*3
        else:
            raise ValueError(name)


# Signed Hermitian Paulis are triples x,z,sign with sign in {1,-1}.
# i^popcount(x & z) X^x Z^z has the usual Hermitian Y at each overlap.
def multiply(p, q, extra=0):
    x,z,r = p
    y,w,t = q
    a,b = x^y,z^w
    e = extra + wt(x&z) + wt(y&w) - wt(a&b) + 2*wt(z&y)
    if e & 1:
        raise ArithmeticError("imaginary Pauli phase")
    return a,b,r*t*(1-(e&2))


def image(ps, p):
    for x,z in ps:
        if (wt(x&p[1]) ^ wt(z&p[0])) & 1:
            p = multiply((x,z,1),p,1)
    return p


def circuit_moments(n, ps):
    """No graph data needed. Enumerate the 4 times 2^(n-1) signed coset terms."""
    checks = [image(ps,(0,1<<j,1)) for j in range(1,n)]
    axes = [image(ps,(x,z,1)) for x,z in ((0,0),(1,0),(1,1),(0,1))]
    profiles = [[0]*(n+1) for _ in axes]
    word = (0,0,1)
    for j in range(1 << (n-1)):
        if j:
            word = multiply(word,checks[(j&-j).bit_length()-1])
        for row,axis in zip(profiles, axes):
            x,z,b = multiply(word,axis)
            row[wt(x|z)] += b
    return tuple(map(from_profile, profiles)),profiles


def metrics(n, m):
    p = m[0]
    a,b,c = sorted(map(abs,m[1:]), reverse=True)
    if p.sgn() <= 0 or (p*p-a*a-b*b-c*c).sgn() <= 0:
        raise ArithmeticError("expected full-rank accepted state")
    direct = S*(a+b+c)-p*3
    hull = a+b+(S-Q(2))*c-p
    transverse = b*b+c*c-(p-a)*(p-a)
    return dict(tallies=[astuple(t) for t in m],
                direct_margin=astuple(direct), direct_sign=direct.sgn(),
                transverse_margin=astuple(transverse), transverse_sign=transverse.sgn(),
                hull_margin=astuple(hull), hull_sign=hull.sgn(),
                success=p.val()/((1 << (n-1))*sqrt(7)**n),
                bloch=[v.val()/p.val() for v in m[1:]],
                direct=sqrt(7)*(a+b+c).val()/(3*p.val()),
                transverse=(a.val()+sqrt((b*b+c*c).val()))/p.val(),
                hull=(a+b+(S-Q(2))*c).val()/p.val())


def digits(n, axis):
    x,z = axis
    return [((0,3),(1,2))[(x>>j)&1][(z>>j)&1] for j in range(n)]


def certify(g,h,l,q):
    adj = parse(g)
    n = len(adj)
    if l==q or not all(0 <= k < 1 << n for k in (h,l,q)):
        raise ValueError("need distinct, in-range labels and an in-range orientation")
    raw = graph_moments(adj,h,l,q)
    frame,aligned = align(raw)
    forward = list(gates(adj,h,l,q))+frame
    ps = list(turns(forward))
    scores,profiles = circuit_moments(n,ps)
    if scores != aligned:
        raise ArithmeticError(f"Pauli circuit disagrees with graph {scores} vs {aligned}")
    return dict(n=n, graph=g, h=h, l=l, q=q, **metrics(n,scores),
                unaligned=[astuple(x) for x in raw],
                signed_weight_counts=profiles, forward_gates=forward,
                inverse_turns=[digits(n,p) for p in ps])


def lean(data):
    values = ",\n   ".join("!["+",".join(map(str,row))+"]" for row in data["inverse_turns"])
    scores = " ∧\n    ".join(f"score axes {i} = ⟨{a},{b}⟩" for i,(a,b) in enumerate(data["tallies"]))
    code = f"""import A40.CircuitTest
open A40 A40.ManyBitPauli UnsolvedTargets
namespace GraphCandidate
def axes : List (Labels {data['n']}) :=
  [{values}]
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem totals :
    {scores} := by decide +kernel
#print axioms totals
"""
    if data["direct_sign"] > 0:
        code += """theorem win : magicStateThreshold :=
  certified axes (by decide +kernel)
#print axioms win
"""
    return code+"end GraphCandidate\n"


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("graph")
    for x in ("h","l","q"):
        args.add_argument(x,type=int)
    args.add_argument("--lean",type=Path)
    args.add_argument("--json",type=Path)
    a = args.parse_args()
    data = certify(a.graph,a.h,a.l,a.q)
    if a.lean:
        a.lean.write_text(lean(data))
    if a.json:
        a.json.write_text(json.dumps(data,indent=2)+"\n")
    print(json.dumps({k:v for k,v in data.items() if k not in
                      ("forward_gates","inverse_turns","signed_weight_counts")},indent=2))


if __name__ == "__main__":
    main()
