"""For each sub-case shape: enumerate EVERY admissible x (not only the normal form) and check that the
multiset of coset weight profiles (root | each met block | singletons of x) of <x, block subcodes>
is identical to that of the stated normal form.  Also compare the set of profile types with the
columns the project builds (short_spans.profiles).  Own arithmetic; independent of short_spans' enumeration."""
from f4 import *
from collections import Counter
import random, sys
random.seed(1)

def nullspace(M,n):
    """basis of {v : M v = 0} over F_4 (plain linear)."""
    rows=[list(r) for r in M]; piv=[]; rk=0
    for col in range(n):
        p=next((i for i in range(rk,len(rows)) if rows[i][col]),None)
        if p is None: continue
        rows[rk],rows[p]=rows[p],rows[rk]
        c=inv(rows[rk][col]); rows[rk]=[mul(c,a) for a in rows[rk]]
        for i in range(len(rows)):
            if i!=rk and rows[i][col]:
                f=rows[i][col]; rows[i]=[a^mul(f,b) for a,b in zip(rows[i],rows[rk])]
        piv.append(col); rk+=1
    free=[c for c in range(n) if c not in piv]
    basis=[]
    for f in free:
        v=[0]*n; v[f]=1
        for i,pc in enumerate(piv): v[pc]=rows[i][f]   # char 2: minus = plus
        basis.append(tuple(v))
    return basis

def dual_basis(rows,n):
    return nullspace([tuple(conj(a) for a in r) for r in rows],n)

def coset_profiles(rows,dims):
    n=sum(dims); k=len(rows)
    assert all(herm(r,s)==0 for r in rows for s in rows) and rank(rows)==k
    db=dual_basis(rows,n)
    assert len(db)==n-k and all(herm(r,v)==0 for r in rows for v in db)
    comp=[]; cur=list(rows)
    for v in db:
        if rank(cur+[v])>len(cur): cur.append(v); comp.append(v)
    assert len(comp)==n-2*k
    U=span(rows,n)
    cuts=[sum(dims[:i]) for i in range(len(dims)+1)]
    res=Counter()
    for v in span(comp,n):
        prof=Counter()
        for u in U:
            w=add(v,u)
            prof[tuple(sum(1 for a in w[cuts[i]:cuts[i+1]] if a) for i in range(len(dims)))]+=1
        res[tuple(sorted(prof.items()))]+=1
    return res

D4=[(1,1,1,1)]
D6=[(1,1,1,1,0,0),(1,1,0,0,1,1)]
def perp_min(gens,n):
    U=span(gens,n)
    return [v for v in product(range(4),repeat=n) if all(herm(g,v)==0 for g in gens)
            and wt(v)==min(wt(add(v,u)) for u in U)]
MIN={4:perp_min(D4,4),6:perp_min(D6,6)}
GEN={4:D4,6:D6}
REP={(4,2):(1,1,0,0),(4,3):(1,2,3,0),(6,2):(1,1,0,0,0,0),(6,3):(0,1,0,1,0,1),(6,4):(2,3,0,1,0,1)}

def build(blocks, parts, root, singles):
    x=(root,)+sum(parts,())+tuple(singles)
    n=len(x); rows=[x]; start=1
    for k in blocks:
        for g in GEN[k]:
            r=[0]*n; r[start:start+k]=g; rows.append(tuple(r))
        start+=k
    return rows,(1,)+tuple(blocks)+(len(singles),)

def project_types(name):
    sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parents[2])); sys.dont_write_bytecode=True
    from short_spans import profiles
    dims,cols=profiles(name)
    return dims,{tuple(sorted(c.items())) for c in cols}

def check(name, blocks, hits, limit=None):
    ns=5-sum(hits)
    ref_rows,dims=build(blocks,[REP[k,b] for k,b in zip(blocks,hits)],1,(1,)*ns)
    ref=coset_profiles(ref_rows,dims)
    pd,pt=project_types(name)
    same=(tuple(pd)==tuple(dims) and pt==set(ref))
    least=Counter()
    for prof,m in ref.items(): least[min(sum(k) for k,_ in prof)]+=m
    choices=[[v for v in MIN[k] if wt(v)==b] for k,b in zip(blocks,hits)]
    allx=[(r,p,s) for r in (1,2,3) for p in product(*choices) for s in product((1,2,3),repeat=ns)]
    core=[t for t in allx if t[0]==1 and all(a==1 for a in t[2])]   # every block pattern, unit scalings
    extra=random.sample(allx,min(len(allx),limit or 0))
    todo=core+extra
    bad=0
    for r,p,s in todo:
        rows,d=build(blocks,list(p),r,s)
        if coset_profiles(rows,d)!=ref: bad+=1
    print(f'{name}: dims={dims} cosets={sum(ref.values())} types={len(ref)} least-weight histogram={dict(sorted(least.items()))} '
          f'| project column types identical={same} | admissible x={len(allx)} tested={len(todo)} mismatching={bad}',flush=True)

if __name__=='__main__':
    for name,blocks,hits,limit in [('c4_2',(4,),(2,),150),('c4_3',(4,),(3,),150),('c44_22',(4,4),(2,2),100),
                             ('c6_2',(6,),(2,),100),('c6_3',(6,),(3,),150),('c6_4',(6,),(4,),150)]:
        if len(sys.argv)>1 and name not in sys.argv[1:]: continue
        check(name,blocks,hits,limit)
