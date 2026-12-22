#!/usr/bin/env python3
"""Seeds for the one-check search. Bit j is wire j, starting at 0."""
from argparse import ArgumentParser
from random import Random
from certificate import parse, indices


def encode(adj):
    n = len(adj)
    g = [63+n] + [63]*((n*(n-1)//2+5)//6)
    t = 0
    for j in range(1,n):
        for i in range(j):
            g[1+t//6] += ((adj[j]>>i)&1) << (5-t%6)
            t += 1
    return "".join(map(chr,g))


def erase(v,i):
    return (v & ((1<<i)-1)) | ((v>>(i+1))<<i)


def delete(seed,i):
    g,h,l,q=seed
    adj=parse(g)
    return (encode([erase(x,i) for j,x in enumerate(adj) if j!=i]),
            erase(h,i),erase(l,i),erase(q,i))


FIVE=("DqK",0,0,31)


def grow(seed,i):
    """Replace one input by the five-input boundary gadget in its proper frame."""
    g,h,l,q=seed
    adj=parse(g)
    n=len(adj)-1
    nb=erase(adj[i],i)
    block=31<<n
    out=[erase(x,i) | (block if x&(1<<i) else 0) for j,x in enumerate(adj) if j!=i]
    out.extend(nb | (a << n) for a in parse(FIVE[0]))
    def label(w):
        return (erase(w,i)^nb) | (block if w&(1<<i) else 0)
    return encode(out),erase(h,i)|(0 if h&(1<<i) else block),label(l),label(q)


def random_seed(n,rng):
    adj=[0]*n
    for j in range(1,n):
        adj[j]=rng.getrandbits(j)
        for i in indices(adj[j]):
            adj[i] |= 1<<j
    l=rng.getrandbits(n)
    return encode(adj),rng.getrandbits(n-1),l,l^rng.randrange(1,1<<n)


def main():
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("family",choices=("five","random"))
    ap.add_argument("n",type=int,choices=range(2,22))
    ap.add_argument("count",type=int,nargs="?",default=1)
    ap.add_argument("--seed",type=int,default=40)
    args=ap.parse_args()
    rng=Random(args.seed)
    for _ in range(args.count):
        if args.family=="random":
            pair=random_seed(args.n,rng)
        else:
            pair=FIVE
            n=5
            while n<args.n:
                pair=grow(pair,rng.randrange(n))
                n+=4
            while n>args.n:
                choices=[delete(pair,j) for j in range(n)]
                pair=rng.choice([p for p in choices if p[2]!=p[3]])
                n-=1
        print(*pair)


if __name__=="__main__":
    main()
