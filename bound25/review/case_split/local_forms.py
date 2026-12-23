"""Brute-force check of Facts 2 and 3 (local normal forms) with independent arithmetic."""
from f4 import *
from collections import Counter, defaultdict

def analyse(name, n, gens, group):
    U=set(span(gens,n))
    assert len(U)==4**len(gens)
    perp=[v for v in product(range(4),repeat=n) if all(herm(g,v)==0 for g in gens)]
    assert len(perp)==4**(n-len(gens)), len(perp)
    cosets={}
    for v in perp:
        key=min(add(v,u) for u in U)
        cosets.setdefault(key,[]).append(v)
    print(f'{name}: |U|={len(U)} |U^perp|={len(perp)} cosets={len(cosets)}')
    least=Counter(min(map(wt,c)) for c in cosets.values())
    print('  cosets by least weight:',dict(sorted(least.items())))
    # all vectors of least weight in their coset
    minimal=[v for c in cosets.values() for v in c if wt(v)==min(map(wt,c))]
    print('  minimal vectors by weight:',dict(sorted(Counter(map(wt,minimal)).items())))
    # orbits of minimal vectors under the stated group
    seen=set(); orbits=[]
    for v in minimal:
        if v in seen: continue
        orb={g(v) for g in group}
        # closure
        frontier=set(orb)
        while frontier:
            new={g(w) for w in frontier for g in group}-orb
            orb|=new; frontier=new
        assert orb<=set(minimal), 'group does not preserve minimal set'
        seen|=orb; orbits.append((min(orb),len(orb),wt(v)))
    print('  orbits of minimal vectors (rep, size, weight):')
    for o in sorted(orbits,key=lambda o:(o[2],o[0])): print('    ',o)
    return U,perp,cosets,minimal

# ---- D4
def d4_group():
    gs=[]
    for p in permutations(range(4)):
        for c in (1,2,3):
            gs.append(lambda v,p=p,c=c: tuple(mul(c,v[i]) for i in p))
    return gs
U,perp,cosets,minimal=analyse('D4',4,[(1,1,1,1)],d4_group())
# explicit statements of Fact 2
w4=[v for v in perp if wt(v)==4]
print('  weight-4 vectors orthogonal to tetrad:',len(w4),' value multisets:',sorted(set(tuple(sorted(v)) for v in w4)))
assert all(len(set(v))<=2 for v in w4)             # (a,a,a,a) or (a,a,b,b) up to order
assert all(min(wt(add(v,u)) for u in U)<4 for v in w4)   # never least weight
assert not [v for v in perp if wt(v)==1]
w2=[v for v in perp if wt(v)==2]; assert all(len(set(v)-{0})==1 for v in w2)
w3=[v for v in perp if wt(v)==3]; assert all(set(v)=={0,1,2,3} for v in w3)
print('  weight-2:',len(w2),' weight-3:',len(w3),' all minimal:',set(w2+w3)==set(m for m in minimal if wt(m)))
# which elements of the full monomial group preserve U? (is "one common scalar" the only scaling freedom)
cnt=0; diag_only=0
for p in permutations(range(4)):
    for d in product((1,2,3),repeat=4):
        img=tuple(mul(d[i],1) for i in p)
        if img in U:
            cnt+=1
            if len(set(d))>1: diag_only+=1
print('  monomial maps preserving span(1111):',cnt,'(expected 24*3=72); with non-constant scaling:',diag_only)

# ---- D6
def d6_group():
    gs=[]
    for p in permutations(range(3)):
        for sw in product((0,1),repeat=3):
            for c in (1,2,3):
                idx=[]
                for j in range(3):
                    a,b=2*p[j],2*p[j]+1
                    idx+= [b,a] if sw[j] else [a,b]
                gs.append(lambda v,idx=tuple(idx),c=c: tuple(mul(c,v[i]) for i in idx))
    return gs
G6=[(1,1,1,1,0,0),(1,1,0,0,1,1)]
U6,perp6,cosets6,minimal6=analyse('D6',6,G6,d6_group())
assert set(U6)=={(a,a,b,b,c,c) for a in range(4) for b in range(4) for c in range(4) if a^b^c==0}
assert all((v[0]^v[1])==(v[2]^v[3])==(v[4]^v[5]) for v in perp6)
reps=[(1,1,0,0,0,0),(0,1,0,1,0,1),(2,3,0,1,0,1)]
G=d6_group()
orb=set()
for r in reps:
    assert r in perp6
    orb|={g(r) for g in G}
nonzero_min={m for m in minimal6 if wt(m)}
print('  minimal nonzero vectors:',len(nonzero_min),' covered by the three stated forms under (pair perms, swaps, scalar):',nonzero_min==orb, len(orb))
# full monomial automorphism group of D6
cnt=0; bad=0
U6s=set(U6)
for p in permutations(range(6)):
    # quick filter: pair structure must be preserved
    for d in product((1,2,3),repeat=6):
        ok=True
        for g in G6:
            img=tuple(mul(d[i],g[p[i]]) for i in range(6))
            if img not in U6s: ok=False;break
        if ok:
            cnt+=1
            if len(set(d))>1: bad+=1
print('  monomial maps preserving D6:',cnt,'(expected 48*3=144); with non-constant scaling:',bad)
