"""Fact 4 by brute force: every pair x,y of weight-6 vectors with supports {0..5} and {0,1,6..9} that are
orthogonal is carried to the stated generators by coordinate scalings (and a scalar on y); and the coset
profile types of the stated code agree with the project's p10 columns."""
import sys, random
sys.dont_write_bytecode=True
from f4 import *
from shapes import coset_profiles, project_types
X0=(1,1,1,1,1,1,0,0,0,0); Y0=(1,1,0,0,0,0,1,1,1,1)
n_orth=n_ok=0
for xs in product((1,2,3),repeat=6):
    x=xs+(0,0,0,0)
    for ya in product((1,2,3),repeat=2):
        # only the two shared entries of y matter for orthogonality
        y=ya+(0,0,0,0)+(1,1,1,1)
        if herm(x,y): continue
        n_orth+=1
        # scale coordinates 0..5 by x_i^{-1}; then y on the shared sites must be constant
        c=[inv(a) for a in xs]+[1]*4
        y2=tuple(mul(ci,a) for ci,a in zip(c,y))
        if y2[0]==y2[1]!=0: n_ok+=1
print('orthogonal (x, y-shared-entries) combinations:',n_orth,' with y constant on the two shared sites after scaling x to all-one:',n_ok)
dims=(1,1,8)
ref=coset_profiles([X0,Y0],dims)
pd,pt=project_types('p10')
least={}
from collections import Counter
h=Counter()
for prof,m in ref.items(): h[min(sum(k) for k,_ in prof)]+=m
print('p10: cosets',sum(ref.values()),'types',len(ref),'least-weight histogram',dict(sorted(h.items())),'| project column types identical =',tuple(pd)==dims and pt==set(ref))
random.seed(7); bad=0; tested=0
for _ in range(12):
    x=tuple(random.randint(1,3) for _ in range(6))+(0,)*4
    y=[random.randint(1,3),0,0,0,0,0]+[random.randint(1,3) for _ in range(4)]
    for a in (1,2,3):
        y[1]=a
        if herm(x,tuple(y))==0:
            tested+=1
            if coset_profiles([x,tuple(y)],dims)!=ref: bad+=1
print('random unnormalised orthogonal pairs tested:',tested,' profile multisets differing from the normal form:',bad)
