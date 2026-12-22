#!/usr/bin/env python3
"""Exact test of every one-check change of a specified stabilizer code.

No floating-point thresholds or graph enumeration. Only the order of the
reported strictly subthreshold records uses floats.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
from math import sqrt
from certificate import Q,S,parse,wt,certify


def walsh(a):
    k=1
    while k<len(a):
        for i in range(0,len(a),2*k):
            for j in range(i,i+k):
                x,y=a[j],a[j+k]
                a[j],a[j+k]=x+y,x-y
        k*=2


def bands(adj,h,v):
    """Walsh bands M[j,j] and M[j^v,j]. Each complex entry is (a,b,c,d)
    for the ordered basis 1, sqrt(7), i, i sqrt(7).
    """
    n=len(adj)
    L=1<<n
    d=[[0]*L for _ in range(2)]
    b=[[0]*L for _ in range(4)]
    e=[1]*L
    z=[0]*L
    for x in range(L):
        if x:
            y=x&(x-1)
            a=adj[(x^y).bit_length()-1]
            e[x]=e[y]*(1-2*(wt(y&a)&1))
            z[x]=z[y]^a
        for delta,band in ((0,d),(v,b)):
            a=z[x]^delta
            y=x&a
            j=n-wt(x|a)
            k=wt(y)+2*(wt(y&h)+wt(x&delta))
            band[(k&1)*2+j%2][x]=e[x]*(1-(k&2))*7**(j//2)
    for row in d+b:
        walsh(row)
    return list(zip(*d)),list(zip(*b)),e


def column(e,h,l):
    L=len(e)
    vals=[(sign*(1-2*(wt(l&x)&1)),0,0,0) for x,sign in enumerate(e)]
    k=1
    while k<L:
        u=-1 if h&k else 1
        for i in range(0,L,2*k):
            for j in range(i,i+k):
                a,b,c,d=vals[j]
                p,q,r,s=vals[j+k]
                vals[j]=(7*b+a+p+u*r,a+b+q+u*s,7*d+c+r-u*p,c+d+s-u*q)
                vals[j+k]=(a-u*c+7*q-p,b-u*d+p-q,c+u*a+7*s-r,d+u*b+r-s)
        k*=2
    out=[]
    for row in zip(*vals):
        line=[s*x for s,x in zip(e,row)]
        walsh(line)
        if any(x%L for x in line):
            raise ArithmeticError("nonintegral entry")
        out.append([x//L for x in line])
    return list(zip(*out))


def turn(x,k):
    a,b,c,d=x
    return (x,(-c,-d,a,b),(-a,-b,-c,-d),(c,d,-a,-b))[k%4]


def conj(x):
    a,b,c,d=x
    return a,b,-c,-d


def block_scores(data):
    """Each result is proportional to trace and X,Y,Z moments.
    A block corresponds to two logical qubits. Project onto one of the
    30 signed Pauli eigenspaces, leaving a single logical qubit.
    """
    m=[[None]*4 for _ in range(4)]
    w=list(map(lambda row: Q(*row), data[:4]))
    for (i,j),val in zip(combinations(range(4),2),data[4:]):
        m[j][i]=val
        m[i][j]=conj(val)
        yield (0,i,j),(w[i]+w[j],Q(*val[:2])*2,Q(*val[2:])*2,w[i]-w[j])
    for a in (1,2,3):
        r=2 if a==1 else 1
        t=r^a
        for f in range(4):
            # Basis (|0> + i^f |a>), (|r> + i^(f+2j) |t>), divided by sqrt(2).
            x=w[0]+w[a]+Q(*turn(m[a][0],-f)[:2])*2
            for j in (0,1):
                k=f+2*j
                y=w[r]+w[t]+Q(*turn(m[t][r],-k)[:2])*2
                z=tuple(map(sum,zip(m[r][0],turn(m[r][a],f),turn(m[t][0],-k),turn(m[t][a],f-k))))
                yield (a,f,j),(x+y,Q(*z[:2])*2,Q(*z[2:])*2,x-y)


def blocks(seed):
    g,h,l,q=seed
    adj=parse(g)
    v=l^q
    d,b,e=bands(adj,h,v)
    c=column(e,h,l)
    f=column(e,h,q)
    if c[l] != (*d[l],0,0) or f[q] != (*d[q],0,0) or c[q]!=b[l] or f[l]!=b[q]:
        raise ArithmeticError("inconsistent entries")
    for u in range(1,len(e)):
        if u & (v&-v):
            continue
        r,t=l^u,q^u
        yield u,(d[l],d[q],d[r],d[t],b[l],c[r],c[t],f[r],f[t],b[r])


def check(seed):
    source=certify(*seed)
    n=source["n"]
    values={}
    counts=Counter()
    best=(-1.,None)
    for u,data in blocks(seed):
        if data in values:
            values[data][1]+=1
        else:
            values[data]=[u,1]
    for data,(u,num) in values.items():
        for move,(p,x,y,z) in block_scores(data):
            if p.sgn()<=0:
                raise ArithmeticError("nonpositive success")
            a,b,c=sorted((abs(x),abs(y),abs(z)),reverse=True)
            delta=S*(a+b+c)-p*3
            hull=a+b+(S-Q(2))*c-p
            trans=b*b+c*c-(p-a)*(p-a)
            if delta.sgn()>0 or hull.sgn()>0 or trans.sgn()>0:
                raise ValueError(f"check candidate {seed}, syndrome {u}, move {move}, {(p,x,y,z)}")
            equal=move==(0,0,1)
            counts["checked"]+=num
            counts["unchanged"]+=equal*num
            counts["direct_tie"]+=(delta.sgn()==0)*num
            counts["hull_tie"]+=(hull.sgn()==0)*num
            counts["transverse_tie"]+=(trans.sgn()==0)*num
            if not equal:
                value=sqrt(7)*(a+b+c).val()/(3*p.val())
                if value>best[0]:
                    best=value,(u,*move)
    expected=(1<<(n-1))-1
    if counts["checked"]!=30*expected or counts["unchanged"]!=expected:
        raise ArithmeticError("incomplete neighborhoods")
    return counts,len(values),best


def main():
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("graph")
    for name in ("h","l","q"):
        ap.add_argument(name,type=int)
    args=ap.parse_args()
    seed=args.graph,args.h,args.l,args.q
    counts,number,best=check(seed)
    print(*seed,dict(counts),"distinct_blocks",number,"best_other",best)


if __name__=="__main__":
    main()
