"""Extra cases at n=25. Every residual layout is marked in full."""
from collections import Counter
from pathlib import Path
import gzip
import json
import sys

from check_bounds import check_system, expand, require
from coverage import applies, cases
from split_bounds import System, block_size


def repeated(tag,k):
    """Aggregate the physical weights of k blocks of one non-root type."""
    if k==0:
        return ()
    if k==1:
        return (tag,)
    return ({'d4':'r','d6':'u','e5':'v'}[tag]+str(k*block_size(tag)),)


def refine(others):
    """Yield (marks, exclusion) for a root outside every tetrad."""
    if not others:
        # No weight-six word through the root, or one with no partner
        # meeting it in one input, or a pair with such an intersection.
        yield ('s1',),'no6'
        yield ('w6',),'unpaired'
        yield ('p10',),''
    elif set(others)=={'d4'}:
        k=len(others)
        tail=repeated('d4',k)
        yield ('s1',)+tail,'no6'
        if 6+4*k<=26:
            yield ('w6',)+tail,'avoid'
        # One rooted word meeting exactly one or two D4 blocks.
        for hits in ('2','3','22','23'):
            j=len(hits)
            if j<=k and 6+4*k-sum(map(int,hits))<=26:
                yield ('c'+'4'*j+'_'+hits,)+repeated('d4',k-j),''
    elif others==('d6',):
        yield ('s1','d6'),'no6'
        yield ('w6','d6'),''
        for b in (2,3,4):
            yield ('c6_'+str(b),),''
    elif others==('d4',)*5+('e5',):
        yield ('s1','r8','r12','e5'),''
    else:
        tail=sum((repeated(tag,k) for tag,k in sorted(Counter(others).items())),())
        yield ('s1',)+tail,''


def plans():
    todo=set(cases(25))
    for marks,cap in json.loads(Path(__file__).with_name('layouts25.json').read_text()):
        require(cap is None or type(cap) is int and cap>=0,'bad cap')
        marks=tuple(marks)
        allowed={'d'+str(i) for i in range(4,27,2)} | {'e5','e7','s1','r8','r16','r20'}
        require(set(marks)<=allowed,'bad layout')
        covered={c for c in todo if applies(25,marks,4,cap,c)}
        require(covered,'inapplicable or redundant layout')
        todo-=covered
        yield marks,4,cap,''
    for root,others in sorted(todo):
        require(root=='s1','uncovered rooted tetrad layout')
        for marks,exclude in refine(others):
            yield marks,6,None,exclude


def system(marks,minimum,exclude):
    s=System(25,marks,minimum)
    if minimum==4:
        return s

    def forbidden(a):
        if not a[0] or sum(a)!=6:
            return False
        if exclude=='no6':
            return True
        if exclude=='unpaired':
            return a[1]==1
        if exclude=='avoid':
            return a[2]>0
        raise ValueError(exclude)

    keep=list(range(s.dim))
    if exclude:
        keep=[j for j,col in enumerate(expand(s)) if not any(forbidden(a) for a,v in col if v)]
    # Leave the small-weight variables free when eliminating the equalities.
    # They typically have much smaller values than the high-weight counts.
    keep.sort(key=lambda i: -min(w for (_,w),mult in s.weights[i].items() if mult))
    for name in ('columns','weights','unit','a4'):
        v=getattr(s,name)
        setattr(s,name,[v[j] for j in keep])
    s.dim=len(keep)
    return s


def check(path):
    systems=tests=comparisons=0
    with gzip.open(path,'rt') as f:
        for marks,minimum,cap,exclude in plans():
            row=json.loads(f.readline())
            require(row[:4]==[list(marks),minimum,cap,exclude],'wrong refinement')
            s=system(marks,minimum,exclude)
            ni,nc=check_system(25,marks,minimum,cap,row[4],s)
            systems+=1
            tests+=ni
            comparisons+=nc
        require(f.read()=='','extra systems')
    print(f'n=25  cases={len(list(cases(25)))}  systems={systems}')
    print(f'Passed {tests} identities and {comparisons} integer coefficient comparisons.')


if __name__=='__main__':
    check(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name('bounds25.jsonl.gz'))
