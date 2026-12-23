"""Independent F_4 arithmetic. Elements 0,1,2,3 = 0,1,w,w^2 (w^2=w+1). Addition = xor."""
from itertools import product, permutations
def mul(a,b):
    if a==0 or b==0: return 0
    # nonzero elements are w^(a-1); multiply by adding exponents mod 3
    return (a-1+b-1)%3+1
def inv(a):
    assert a
    return (3-(a-1))%3+1
def conj(a):  # a -> a^2
    return mul(a,a)
def herm(u,v):
    s=0
    for a,b in zip(u,v): s^=mul(conj(a),b)
    return s
def add(u,v): return tuple(a^b for a,b in zip(u,v))
def smul(c,u): return tuple(mul(c,a) for a in u)
def wt(u): return sum(1 for a in u if a)
def span(rows,n):
    out=[(0,)*n]
    for r in rows:
        out=[add(t,smul(c,r)) for t in out for c in range(4)]
    return out
def rank(rows):
    rows=[list(r) for r in rows]; rk=0
    if not rows: return 0
    n=len(rows[0])
    for col in range(n):
        p=next((i for i in range(rk,len(rows)) if rows[i][col]),None)
        if p is None: continue
        rows[rk],rows[p]=rows[p],rows[rk]
        c=inv(rows[rk][col]); rows[rk]=[mul(c,a) for a in rows[rk]]
        for i in range(len(rows)):
            if i!=rk and rows[i][col]:
                f=rows[i][col]; rows[i]=[a^mul(f,b) for a,b in zip(rows[i],rows[rk])]
        rk+=1
    return rk
# self-test of the field
assert all(mul(a,inv(a))==1 for a in (1,2,3))
assert mul(2,2)==3 and mul(2,3)==1 and mul(3,3)==2 and (2^1)==3   # w^2=w+1
assert all(mul(a,b^c)==mul(a,b)^mul(a,c) for a in range(4) for b in range(4) for c in range(4))
