"""Two independent checks of weight four with identical support.

The proof data give column indices. Solve for their masses and check
every entry using only fractions in Q[i,sqrt(7)]. See PARITY.md.
"""
from itertools import product
from pathlib import Path
import json
from parity_check import F, R, z, o, i, t, rho
from output_check import h, solve, word_image, wt

bases = [
    ((1,4),(2,8)), ((1,6),(2,9)), ((1,12),(3,8)), ((1,14),(3,9)),
    ((2,12),(3,4)), ((2,13),(3,5)), ((4,9),(6,8)), ((4,11),(6,10)),
    ((5,9),(7,8)), ((5,11),(7,10))]
# Indices within each triple are X, Z, Y. Right Kronecker factor is wire 0.
axes = [(o,z,z),(z,o,z),(z,z,o),(-o,z,z),(z,-o,z),(z,z,-o)]
states = axes + list(product((-t,t), repeat=3))
facets = []
for signs in product((-o,o), repeat=3):
    for j in range(3):
        facets.append(tuple(a*h if k == (2+j)%3 else a for k,a in enumerate(signs)))
pairs = (list(product(states,states)),
         list(product(states,facets))+list(product(facets,states)))

def column(marked,index):
    q,j=divmod(index,len(pairs[marked]))
    assert 0 <= q < len(bases)
    a,b=pairs[marked][j]
    result=word_image(bases[q],b,a)
    return [result[u] for u in range(16)]

def basis(v,ex,ez):
    # |v> -> (|u> + ex |complement u>)/sqrt(2).
    # X images are X0 X1, X0 X2, Z images are Z0 Z2, Z0 Z1.
    u=(wt(v)%2) + 2*v + 8*int(ez<0)
    return [(u,o),(u^15,R(F(ex)))]

def target(marked,nu,ex,ez):
    # M = 4 V^* (rho_0 tensor ... tensor rho_3) V.  The input entries
    # below are for twice each state, so the net prefactor is 1/8.
    local=[rho(t,-t if k<nu else t,t) for k in range(4)]
    if marked:
        w=R(F(0),F(-1,3))
        local[3]=rho(w,w,w)
    def entry(a,b):
        value=z
        for u,su in basis(a,ex,ez):
            for v,sv in basis(b,ex,ez):
                r=su*sv
                for k,M in enumerate(local):
                    r=r*M[2*((u>>k)&1)+((v>>k)&1)]
                value=value+r
        return value*R(F(1,8))
    M=[[entry(a,b) for b in range(4)] for a in range(4)]
    # tr(M P) for P = i^wt(x & z) X^x Z^z.
    out=[]
    for u in range(16):
        x,b=u&3,u>>2
        out.append(sum((M[v][v^x]*(o if wt(v&b)%2==0 else -o)
                        for v in range(4)),z)*(o,i,-o,-i)[wt(x&b)])
    return out,M

def check(case,indices):
    cols=[column(case[0],j) for j in indices]
    rhs,M=target(*case)
    mass=solve(cols,rhs)
    assert all(r.positive() for r in mass)
    coeff=[sum((r*c[j] for r,c in zip(mass,cols)),z) for j in range(16)]
    assert coeff==rhs
    for u in range(4):
        for v in range(4):
            x=u^v
            entry=sum((coeff[x+4*b]*(o,i,-o,-i)[wt(x&b)]*
                       (o if wt(v&b)%2==0 else -o) for b in range(4)),z)
            assert entry==R(F(4))*M[u][v]

if __name__=="__main__":
    data=json.loads(Path(__file__).with_name("four-seeds.json").read_text())
    cases=list(product([0,1],range(4),[1,-1],[1,-1]))
    assert len(cases)==len(data)==32
    for c,j in zip(cases,data):
        check(c,j)
    print("Two weight-four checks with identical support, all 32 cases verified.")
    print("16 Pauli coefficients and 16 matrix entries per case.")
    print("All",sum(map(len,data)),"masses strictly positive.")
