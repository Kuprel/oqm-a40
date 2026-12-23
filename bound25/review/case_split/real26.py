"""Same referee test at the real length N=26 (chunked enumeration of the 4^13 words)."""
import sys, random, time, json
sys.dont_write_bytecode=True
import numpy as np
from collections import Counter
import realcodes as R
from f4 import mul, inv, conj, herm, add, smul, wt, rank
N=26

def headspan(packed):
    L=R.low(N); out=[0]
    for g in packed:
        g2=R.wmulp(g,L); out=[h^c for h in out for c in (0,g,g2,g^g2)]
    return out

def analyse26(G,c=3):
    packed=[R.pack(g) for g in G]
    tailW=R.enumerate_words(packed[c:],N)
    hist=Counter(); four=[]; six=[]
    for h in headspan(packed[:c]):
        W=tailW^np.uint64(h); lv=R.live(W,N); wts=np.bitwise_count(lv)
        u,cn=np.unique(wts,return_counts=True)
        for a,b in zip(u.tolist(),cn.tolist()): hist[a]+=b
        m=wts==4
        if m.any(): four+=list(zip(W[m].tolist(),lv[m].tolist()))
        m=wts==6
        if m.any(): six+=W[m].tolist()
    assert sum(hist.values())==4**13
    return R.structure(G,N,hist,four,six)

def coset_profiles_big(S,urows,groups,c=3):
    G=S['G']
    assert rank(urows)==len(urows)
    comp=[]; cur=list(urows)
    for g in G:
        if rank(cur+[g])>len(cur): cur.append(g); comp.append(g)
    assert len(comp)==N//2-len(urows), 'marked rows are not in the code'
    tailW=R.enumerate_words([R.pack(g) for g in comp[c:]+list(urows)],N)
    masks=[R.gmask(g) for g in groups]
    rows=set()
    for h in headspan([R.pack(g) for g in comp[:c]]):
        lv=R.live(tailW^np.uint64(h),N)
        key=np.zeros(len(lv),dtype=np.uint64)
        for j,m in enumerate(masks):
            key|=np.bitwise_count(lv&m).astype(np.uint64)<<np.uint64(5*j)
        key=np.sort(key.reshape(-1,4**len(urows)),axis=1)
        rows.update(map(tuple,np.unique(key,axis=0).tolist()))
    dec=lambda k: tuple((k>>(5*j))&31 for j in range(len(groups)))
    return {tuple(sorted(dec(k) for k in row)) for row in rows}
R.COSETS=coset_profiles_big

def residual():
    from coverage import applies, cases
    from pathlib import Path
    todo=set(cases(25))
    for marks,cap in json.loads((Path(__file__).resolve().parents[2] / 'layouts25.json').read_text()):
        todo-={c for c in todo if applies(25,tuple(marks),4,cap,c)}
    assert all(root=='s1' for root,_ in todo) and len(todo)==25
    return {tuple(sorted(o)) for _,o in todo}
R.RESIDUAL=residual()
OTHER=[o for o in R.RESIDUAL if o and set(o)!={'d4'} and o!=('d6',)]
assert len(OTHER)==17

def plant26(rng,choice):
    rows=[]; pos=[1]; blocks=[]; kinds=[]
    def pairs(size):
        s=list(range(pos[0],pos[0]+size)); pos[0]+=size; blocks.append(s); kinds.append(size)
        for j in range(2,size,2):
            v=[0]*N
            for i in (s[0],s[1],s[j],s[j+1]): v[i]=1
            rows.append(tuple(v))
    def e5():
        s=list(range(pos[0],pos[0]+5)); pos[0]+=5; blocks.append(s); kinds.append(5)
        for pat in ((1,1,1,1,0),(0,1,2,3,1)):
            v=[0]*N
            for i,a in zip(s,pat): v[i]=a
            rows.append(tuple(v))
    if choice[0]=='d4':
        for _ in range(choice[1]): pairs(4)
    elif choice[0]=='d6': pairs(6)
    elif choice[0]=='other':
        for tag in choice[1]:
            e5() if tag=='e5' else pairs(int(tag[1:]))
    singles=[i for i in range(1,N) if not any(i in b for b in blocks)]
    for pat in choice[2]:
        for attempt in range(50000):
            prev=[w for w in rows if wt(w)==6 and w[0]]
            if pat=='pair':
                if not prev: break
                p=rng.choice(prev); s=rng.choice([i for i in range(1,N) if p[i]])
                sup=[s]+rng.sample([i for i in range(1,N) if not p[i]],4)
            elif pat=='any':
                sup=rng.sample(range(1,N),5)
            else:
                if len(pat)>len(blocks): break
                bl=rng.sample(blocks,len(pat))
                sup=[i for b,m in zip(bl,pat) for i in rng.sample(b,m)]
                if len(singles)<5-len(sup): break
                sup+=rng.sample(singles,5-len(sup))
            v=[0]*N; v[0]=1
            for i in sup: v[i]=rng.randint(1,3)
            v=tuple(v)
            if len(rows)<N//2 and all(herm(g,v)==0 for g in rows) and rank(rows+[v])>len(rows):
                rows.append(v); break
    return rows

def targets():
    t=[('none',None,()),('none',None,((),)),('none',None,((),'pair'))]
    for k in range(1,7):
        t.append(('d4',k,()))
        if k<=5: t.append(('d4',k,((),)))
        for pat in ((2,),(3,),(2,2),(2,3)):
            if len(pat)<=k and 6+4*k-sum(pat)<=26: t.append(('d4',k,(pat,)))
    for pat in ((),((),),((2,),),((3,),),((4,),)): t.append(('d6',1,pat))
    for o in sorted(OTHER): t.append(('other',o,()))
    assert len(t)==56
    t.append(('other',('e5','e5','e5','e5'),((),)))   # 56: four E5 with a planted word on the six free sites
    t.append(('none',None,('any',)))                  # 57
    return t

def run(seed,which):
    rng=random.Random(seed); stats=Counter(); t0=time.time()
    T=targets()
    for idx in which:
        ch=T[idx]
        rows=plant26(rng,ch)
        G=R.complete(rows,N,rng)
        sc=[rng.randint(1,3) for _ in range(N)]
        G=[tuple(mul(c,a) for c,a in zip(sc,g)) for g in G]
        try: S=analyse26(G)
        except R.Skip as e:
            stats['skip',str(e)]+=1
            print(f'  [{time.time()-t0:.0f}s] target {idx} {ch}: skipped ({e})',flush=True); continue
        stats['code']+=1
        roots=S['singles'][:]; rng.shuffle(roots)
        if 0 in roots: roots.remove(0); roots.insert(0,0)
        before={k:v for k,v in stats.items() if k[0]=='system'}
        for r in roots[:1]:
            stats['root']+=1
            words=R.facts(S,r,stats)
            stats['six_through_root']+=len(words)
            for p,c in Counter(tuple(sorted(m for m in h if m)) for _,h in words).items(): stats['pattern',p]+=c
            R.split_checks(S,r,words,stats,rng,cap=1)
        hit=[k[1:] for k,v in stats.items() if k[0]=='system' and v>before.get(k,0)]
        print(f'  [{time.time()-t0:.0f}s] target {idx} {ch}: root={roots[:1]} blocks={sorted(b["tag"] for b in S["blocks"])} '
              f'singles={len(S["singles"])} A4={S["hist"].get(4,0)} A6={S["hist"].get(6,0)} six_through_root={len(words) if roots else None} systems checked={hit}',flush=True)
    print(f'seed={seed} time={time.time()-t0:.0f}s')
    for k in sorted(stats,key=str): print('  ',k,stats[k])

if __name__=='__main__':
    try: run(int(sys.argv[1]),[int(a) for a in sys.argv[2].split(',')])
    except R.Violation as e:
        print('VIOLATION:',e); raise
