"""Direct computational-basis verification, without stabilizer expansion.

All four coefficients (real, imaginary) x (1, sqrt(7)) are int64.
For N <= 6 the absolute coefficient sum is bounded by 2^N * 10^N
even if we replace a pair of radical factors by 7 at every step.
"""
from pathlib import Path
import numpy as np

def overlaps(g):
    n = ord(g[0]) - 63
    assert 2 <= n <= 6
    size = 1 << n
    seq = ''.join(f'{ord(c)-63:06b}' for c in g[1:])
    v = np.arange(size)
    phase = np.ones_like(v)
    edges = [0]*n
    for j in range(n):
        for i in range(j):
            if seq[j*(j-1)//2+i] == '1':
                phase *= 1-2*((v>>i)&(v>>j)&1)
                edges[i] |= 1<<j
                edges[j] |= 1<<i
    # For each h,l, apply the tensor product directly to the graph ket.
    label = np.arange(size**2//2)[:, None]
    a = np.zeros((2,2,len(label),size),dtype=np.int64)
    a[0,0] = phase
    for i in range(n):
        flip = a[:,:,:,v^(1<<i)]
        imag = np.stack((-flip[:,1],flip[:,0]),axis=1)
        x = 1-2*((label>>i)&1)
        y = x*(1-2*((label>>(i+n))&1))
        z = 1-2*((v>>i)&1)
        a = np.stack((7*a[1],a[0])) + z*a + x*flip - y*z*imag
    vals = (a*phase).sum(axis=-1)
    assert not vals[:,1].any()
    assert (vals[:,0]%size==0).all()
    return edges, vals[:,0].T//size

def sign(a,b):
    if a*b>=0: return int(np.sign(a+b))
    return int(np.sign(a)*np.sign(a*a-7*b*b))

def check(g):
    edges, w = overlaps(g)
    count = ties = 0
    for j,e in enumerate(edges):
        for l in range(len(w)):
            if l & ((1<<j)|(e&-e)): continue
            x = w[[l,l^e,l^(1<<j),l^e^(1<<j)]]
            s = x.sum(axis=0)
            assert sign(*s)>0
            xs=sorted(x,key=lambda q:q[0]+q[1]*7**0.5)
            lo,m=xs[0],xs[-1]
            assert all(sign(*(m-q))>=0 and sign(*(q-lo))>=0 for q in xs)
            assert sign(*(14*m-5*s))<=0
            ties += int(sign(*(14*m-5*s))==0)
            # Equivalent convex hull test using the three Pauli coordinates.
            b,c,d=xs[1],xs[2],xs[3]
            axes=[2*(q+d)-s for q in (lo,b,c)]
            axes=[q*sign(*q) for q in axes]
            for q in axes:
                r=sum(axes)-3*q
                assert sign(*((7*r[1],r[0])+7*q-s))<=0
            count+=1
    return count,ties

if __name__=='__main__':
    for n in range(2,7):
        graphs=Path(f'.lake/reps/{n}.g6').read_text().split()
        totals=np.sum([check(g) for g in graphs],axis=0)
        assert tuple(totals)==[(4,2),(24,0),(256,0),(2560,0),(33792,6)][n-2]
        print(f'{n-1} inputs: {totals[0]} quartets, {totals[1]} ties')
