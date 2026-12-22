"""Check both three-input decompositions as equalities of 8 by 8 matrices.

Arithmetic is in Q[s,i]/(s²-7, i²+1), s positive. An element a+b*s
is represented by a pair of rational complex numbers.
"""
from fractions import Fraction as F
from itertools import permutations
from typing import NamedTuple

class R(NamedTuple):
    a: F
    b: F = F(0)
    c: F = F(0)
    d: F = F(0)
    def __add__(self, other):
        return R(*(x+y for x,y in zip(self,other)))
    def __neg__(self):
        return R(*(-x for x in self))
    def __sub__(self, other):
        return self+(-other)
    def __mul__(self, other):
        a,b,c,d=self
        e,f,g,h=other
        return R(a*e+7*b*f-c*g-7*d*h,a*f+b*e-c*h-d*g,
                 a*g+c*e+7*(b*h+d*f),a*h+b*g+c*f+d*e)
    def conj(self):
        return R(self.a,self.b,-self.c,-self.d)
    def positive(self):
        a,b,c,d=self
        assert c==d==0
        return (a>0 or a*a<7*b*b) if b>=0 else (a>0 and a*a>7*b*b)

o=R(F(1))
z=R(F(0))
t=R(F(0),F(1,7))
i=R(F(0),F(0),F(1))
def rho(x,y,w):
    return [o+w, x-i*y, x+i*y, o-w]  # twice the physical state
X,Y,Z,T=rho(o,z,z),rho(z,o,z),rho(z,z,o),rho(t,t,t)

def coeff(a,b,den):
    return R(F(a,den))+R(F(b,den))*t

def verify(parity,terms):
    assert all(p.positive() for p,_,_ in terms)
    assert sum((p for p,_,_ in terms),z)==o+R(F(1-2*parity))*t*t*t
    for u in range(8):
        for v in range(8):
            mask=[2*((u>>j)&1)+((v>>j)&1) for j in range(3)]
            selected=bin(u).count('1')%2==bin(v).count('1')%2==parity
            projected=T[mask[0]]*T[mask[1]]*T[mask[2]] if selected else z
            encoded=z
            if selected:
                # X/Y interchange is complex conjugation followed by S on each site.
                phase=[o,i,-o,-i][(bin(u).count('1')-bin(v).count('1'))%4]
                for p,A,B in terms:
                    for a,b,_ in permutations(mask):
                        val=A[a]*B[b]
                        encoded=encoded+p*(val+phase*val.conj())
            # Encoded matrices use factors of 4, projected matrices 8.
            # Projection carries a factor of 1/2 and averaging contributes 1/12.
            assert R(F(12))*projected==encoded,(parity,u,v,projected,encoded)
    print('Checked 64 entries, parity',parity)

if __name__=="__main__":
    verify(0,[(coeff(3,-7,14),X,X), (coeff(3,-3,14),Y,X),
              (coeff(1,6,7),Z,Z), (coeff(3,0,7),T,Y)])
    verify(1,[(coeff(5,-5,7),Z,X), (coeff(-6,18,7),Z,Z), (coeff(8,-14,7),T,Y)])
