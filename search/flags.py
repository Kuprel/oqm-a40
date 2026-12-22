#!/usr/bin/env python3
"""Finite identities for the all-depth one-check result in flags.md.

Integer coordinates in 1, sqrt(7), i, i sqrt(7). Entries of R=2 sqrt(7) rho.
The ideal isometry is the five-cycle graph pair followed by logical Z.
"""
from collections import Counter
from itertools import product


ZERO=(0,0,0,0)
R=((1,1,0,0),(1,0,-1,0),(1,0,1,0),(-1,1,0,0))
PAULIS=((0,0),(1,0),(1,1),(0,1))
wt=getattr(int,'bit_count',lambda x:bin(x).count('1'))


def turn(x,j):
    a,b,c,d=x
    return (x,(-c,-d,a,b),(-a,-b,-c,-d),(c,d,-a,-b))[j%4]


def mul(v,w):
    a,b,c,d=v
    p,q,r,s=w
    return (a*p+7*b*q-c*r-7*d*s, a*q+b*p-c*s-d*r,
            a*r+7*b*s+c*p+7*d*q, a*s+b*r+c*q+d*p)


def add(v,w):
    return tuple(a+b for a,b in zip(v,w))


def total(terms):
    t=ZERO
    for x in terms:
        t=add(t,x)
    return t


def graph_sign(x):
    edges=((0,1),(1,3),(3,4),(4,2),(2,0))
    return sum((x>>a)&(x>>b)&1 for a,b in edges)%2


def columns(e):
    """The two columns of sqrt(32) E J, stored as powers of i."""
    a,b=PAULIS[1+(e-1)%3] if e else (0,0)
    if e:
        j=(e-1)//3
        a <<= j
        b <<= j
    def phase(y,i):
        x=y^a
        return (wt(a&b)+2*(wt(b&x)+graph_sign(x)+i*(1+wt(x))))%4
    return [[phase(y,i) for y in range(32)] for i in (0,1)]


def physical():
    """Return the 32 by 32 matrix of the tensor power in the syndrome basis."""
    cols=sum((columns(e) for e in range(16)),[])
    if any(total(turn((1,0,0,0),a-b) for a,b in zip(x,y))
           != ((32,0,0,0) if i==j else ZERO)
           for i,x in enumerate(cols) for j,y in enumerate(cols)):
        raise ArithmeticError('the error columns are not orthogonal')
    def entry(x,y):
        m=(1,0,0,0)
        for j in range(5):
            m=mul(m,R[2*((x>>j)&1)+((y>>j)&1)])
        return m
    # Matrix multiplication with unnormalized phase columns. The result
    # equals 32 (2 sqrt(7))^5 p times the normalized two-syndrome blocks.
    raw=[[entry(x,y) for y in range(32)] for x in range(32)]
    right=[[total(turn(v,f) for v,f in zip(row,c)) for row in raw] for c in cols]
    return [[total(turn(v,-f) for v,f in zip(row,c)) for row in right] for c in cols]


def logical(a,b):
    """Entries of P_a R P_b, in row-major order."""
    x,z=PAULIS[a]
    y,w=PAULIS[b]
    return tuple(turn(R[2*(i^x)+(j^y)],y*w+2*w*j-x*z-2*z*i)
                 for i in range(2) for j in range(2))


def mult(a,b):
    x,z=PAULIS[a]
    y,w=PAULIS[b]
    return PAULIS.index((x^y,z^w)),(x*z+y*w-(x^y)*(z^w)+2*z*y)%4


def choices(a,b):
    """Coefficients are in eighths, stored as (A+B sqrt(7))/7."""
    one=(7,0)
    if a==b:
        yield 'equal',[(j,j,0,(7*c,0)) for j,c in enumerate(cap(a)) if c]
    elif not a or not b:
        yield 'one empty',[(j if a else 0,j if b else 0,0,one if j else (0,7))
                           for j in range(4)]
    elif (a-1)//3==(b-1)//3:
        for shift in (1,2):
            yield 'same site',[(0,0,0,one)]+[(i,1+(i-1+shift)%3,0,one) for i in (1,2,3)]
    else:
        for axis in (1,2,3):
            yield 'different sites',[(0,0,0,(14,0))]+[(i,*mult(i,axis),(0,1)) for i in range(4)]


def cap(e):
    return (3,1,1,1) if e else (8,0,0,0)


def verify():
    mat=physical()
    def block(a,b):
        return tuple(mat[2*a+i][2*b+j] for i in range(2) for j in range(2))
    def scaled_sum(terms):
        terms=list(terms)
        return tuple(total(mul((256*x,256*y,0,0),turn(logical(a,b)[i],j))
                           for a,b,j,(x,y) in terms) for i in range(4))
    def times7(m):
        return tuple(tuple(7*x for x in v) for v in m)
    counts=Counter()
    for e in range(16):
        d=scaled_sum((j,j,0,(7*c,0)) for j,c in enumerate(cap(e)))
        if d!=times7(block(e,e)):
            raise ArithmeticError(('diagonal',e))
    for a,b in product(range(16),repeat=2):
        matches=[(name,ts) for name,ts in choices(a,b) if scaled_sum(ts)==times7(block(a,b))]
        if len(matches)!=1:
            raise ArithmeticError(('off-diagonal',a,b,len(matches)))
        name,terms=matches[0]
        for i,e in enumerate((a,b)):
            for j,c in enumerate(cap(e)):
                x,y=7*c,0
                for t in terms:
                    r,s=t[-1]
                    if r<0 or s<0:
                        raise ArithmeticError('negative weight')
                    if t[i]==j:
                        x-=r
                        y+=s
                if x<0 or x*x<7*y*y:
                    raise ArithmeticError(('negative remainder',a,b,i,j))
        counts[name]+=1
    return counts


if __name__=='__main__':
    print('Checked 32 orthogonal columns and every ordered pair of syndromes:',dict(verify()))
