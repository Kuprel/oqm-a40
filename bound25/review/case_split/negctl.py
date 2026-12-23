"""Negative controls: the column-membership test must FAIL when a sub-case is applied to a code outside it."""
import sys, random
sys.dont_write_bytecode=True
import realcodes as R
from collections import Counter
from f4 import mul
rng=random.Random(99); stats=Counter(); res=Counter()
tries=0
while tries<400 and (res['no6_wrong']<5 or res['avoid_wrong']<5 or res['unpaired_wrong']<5 or res['shape_wrong']<5):
    tries+=1
    N=rng.choice([16,18,20])
    kind,rows=R.plant(N,rng)
    G=R.complete(rows,N,rng)
    try: S=R.analyse(G,N)
    except R.Skip: continue
    blocks=S['blocks']; tags=sorted(b['tag'] for b in blocks)
    for r in S['singles'][:2]:
        words=R.facts(S,r,stats)
        supp=lambda x:[i for i in range(N) if x[i]]
        def attempt(name,marks,excl,hg,hr,left):
            try:
                R.check_system(S,marks,excl,hg,hr,left,stats,'neg')
                res[name+'_passed_unexpectedly']+=1
            except R.Violation as e:
                if 'not among kept' in str(e): res[name]+=1
                else: res[name+'_other:'+str(e)[:60]]+=1
        if tags and set(tags)=={'d4'}:
            k=len(tags); tail=('d4',) if k==1 else ('r'+str(4*k),)
            if words and res['no6_wrong']<5:
                attempt('no6_wrong',('s1',)+tail,'no6',[[r],[]],[],blocks)
            miss=[x for x,h in words if not any(h)]; meet=[x for x,h in words if any(h)]
            if miss and meet and res['avoid_wrong']<5 and R.kept_profiles(N-1,('w6',)+tail,'avoid'):
                x=miss[0]
                attempt('avoid_wrong',('w6',)+tail,'avoid',[[r],[i for i in supp(x) if i!=r]],[x],blocks)
            # wrong shape: a word meeting one block in 3 sites checked against the c4_2 columns
            three=[(x,h) for x,h in words if sorted(m for m in h if m)==[3]]
            if three and res['shape_wrong']<5:
                x,h=three[0]; j=[j for j,m in enumerate(h) if m][0]
                inb=set(blocks[j]['sites'])
                hg=[[r],blocks[j]['sites'],[i for i in supp(x) if i!=r and i not in inb]]
                left=[b for i,b in enumerate(blocks) if i!=j]
                marks=('c4_3',)+((('d4',) if k==2 else ('r'+str(4*(k-1)),)) if k>1 else ())
                # use c4_3 columns but drop one singleton from the x-group into the rest: sizes then mismatch -> skip;
                # instead compare against c4_2's column set by lying about the head name
                info=R.kept_profiles(N-1,('c4_2',)+marks[1:],'')
                good=R.kept_profiles(N-1,marks,'')
                if info and good:
                    tg,tr=R.tail_groups(S,left,marks[1:])
                    groups=hg+tg; used={i for g in groups for i in g}; groups=groups+[[i for i in range(N) if i not in used]]
                    profs=R.coset_profiles(S,[x]+blocks[j]['basis']+tr,groups)
                    res['shape_wrong']+= int(bool(profs-info[1]))
                    res['shape_right_ok']+= int(not (profs-good[1]))
        if not tags and res['unpaired_wrong']<5:
            paired=[x for x,_ in words if any(len(set(supp(x))&set(supp(y)))==2 for y,_ in words if y!=x)]
            if paired:
                x=paired[0]
                attempt('unpaired_wrong',('w6',),'unpaired',[[r],[i for i in supp(x) if i!=r]],[x],blocks)
print('codes tried',tries); 
for k in sorted(res): print('  ',k,res[k])
