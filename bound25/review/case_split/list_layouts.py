import sys
sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parents[2]))
sys.dont_write_bytecode=True
from refine import plans, refine
from coverage import cases
from collections import Counter
allc=list(cases(25))
print('cases',len(allc), 'root s1:',sum(1 for r,o in allc if r=='s1'))
pl=list(plans())
print('systems',len(pl), Counter(m for _,m,_,_ in pl))
ref=[p for p in pl if p[1]==6]
for p in ref: print(p)
