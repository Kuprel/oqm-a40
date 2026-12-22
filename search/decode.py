#!/usr/bin/env python3
"""Turn the output of two_checks.cpp into a graph, an actual circuit and exact tallies."""
from argparse import ArgumentParser
from collections import deque
from functools import lru_cache
from pathlib import Path
import json
from certificate import Q,certify,circuit_moments,gates,image,multiply,parse,turns,indices,wt
from seeds import encode


def generators(a,b):
    return tuple(sorted((a,b,multiply(a,b))))


def target(p,q,sector):
    def signed(x,j):
        return x&7,x>>3,1-2*((sector>>j)&1)
    return generators(signed(p,0),signed(q,1))


@lru_cache(None)
def rotations():
    """Each entry maps standard checks Z1,Z2 to a signed rank-two check group."""
    base=generators((0,2,1),(0,4,1))
    paths={base:[]}
    todo=deque([base])
    while todo:
        group=todo.popleft()
        for axis in range(1,64):
            p=axis&7,axis>>3
            after=tuple(sorted(image([p],word) for word in group))
            if after not in paths:
                paths[after]=paths[group]+[p]
                todo.append(after)
    if len(paths)!=1260:
        raise ArithmeticError("incomplete three-qubit table")
    return paths


def change_basis(n,vec):
    """CNOT network sending three independent binary vectors to e0,e1,e2."""
    v=list(vec)
    ans=[]

    def cx(j,k):
        ans.append(("CX",j,k))
        for t,x in enumerate(v):
            v[t]=x^(((x>>j)&1)<<k)
    for i in range(len(v)):
        if not (v[i]>>i)&1:
            p=next(j for j in indices(v[i]) if j>i)
            cx(p,i)
        for j in list(indices(v[i]^(1<<i))):
            cx(i,j)
    if v!=[1,2,4] or max(vec)>=1<<n:
        raise ValueError("bad plane")
    return ans


def graph_form(n,ps):
    """Recover a graph pair from the Z-generator images of an inverse decoder."""
    rows=[(image(ps,(0,1<<i,1)),int(i==0)) for i in range(n)]

    def reduce_x():
        pivots=0
        i=0
        for j in range(n):
            a=next((k for k in range(i,n) if rows[k][0][0]&(1<<j)),None)
            if a is None:
                continue
            rows[i],rows[a]=rows[a],rows[i]
            pivots |= 1<<j
            for k in range(n):
                if k!=i and rows[k][0][0]&(1<<j):
                    rows[k]=(multiply(rows[i][0],rows[k][0]),rows[i][1]^rows[k][1])
            i+=1
        return pivots

    full=(1<<n)-1
    h=full^reduce_x()
    for i,((x,z,sg),b) in enumerate(rows):
        swap=(x^z)&h
        rows[i]=((x^swap,z^swap,sg*(1-2*(wt(x&z&h)&1))),b)
    if reduce_x()!=full:
        raise ArithmeticError("X block is singular")
    d=l=v=0
    adj=[]
    for i,((x,z,sg),b) in enumerate(rows):
        # S-dagger on diagonal entries maps Y to X. Adjust X signs using Z.
        if x!=1<<i:
            raise ArithmeticError("bad pivot")
        d|=x&z
        adj.append(z&~x)
        if sg<0:
            l|=x
        if b:
            v|=x
    l^=d&h
    if any(not (adj[j]>>i)&1 for i,t in enumerate(adj) for j in indices(t)):
        raise ArithmeticError("asymmetric graph")
    return encode(adj),h^d,l,l^v


def decode(seed,choice,tallies=None):
    g,h,l,r=seed
    adj=parse(g)
    n=len(adj)
    u,w,p,q,j=choice
    prefix=list(gates(adj,h,l,l^1))
    # Choosing displacement one in gates() performs no final CNOTs.
    network=prefix+change_basis(n,(r^l,u,w))
    ps=rotations()[target(p,q,j)]+list(turns(network))
    scores,_=circuit_moments(n,ps)
    data=certify(*graph_form(n,ps))

    def canonical(values):
        return [values[0]]+sorted(map(abs,values[1:]))

    if canonical(scores)!=canonical([Q(*x) for x in data["tallies"]]):
        raise ArithmeticError("graph conversion failed")
    if tallies is not None:
        ref=[Q(a,b) for a,b in zip(tallies[::2],tallies[1::2])]
        if [x*8 for x in canonical(scores)]!=canonical(ref):
            raise ArithmeticError("record mismatch")
    return data


def components(seed):
    g,_,l,q=seed
    adj=parse(g)
    n=len(adj)
    adj.append(l^q)
    for j in indices(l^q):
        adj[j]|=1<<n
    left=(1<<(n+1))-1
    sizes=[]
    while left:
        comp=1<<(left.bit_length()-1)
        old=0
        while comp!=old:
            old=comp
            for j in indices(old):
                comp|=adj[j]
        left^=comp
        sizes.append(wt(comp))
    return sizes


def records(path):
    for line in Path(path).read_text().splitlines():
        a=line.split()
        if not a:
            continue
        if a[0]=="seed":
            seed=(a[1],*map(int,a[2:]))
        if a[0] in ("near","tie","check"):
            row=list(map(int,a[2 if a[0]=="near" else 1:]))
            if len(row)!=13:
                raise ValueError(line)
            yield a[0],decode(seed,row[:5],row[5:])


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("log")
    ap.add_argument("--json",type=Path)
    args=ap.parse_args()
    rows=list(records(args.log))
    for kind,data in rows:
        seed=tuple(data[k] for k in ("graph","h","l","q"))
        print(kind,data["direct"],"success",data["success"],"components",components(seed),*seed)
    if args.json:
        args.json.write_text(json.dumps(rows,indent=2)+"\n")
