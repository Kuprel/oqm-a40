import sys,re,glob
sys.dont_write_bytecode=True
sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parents[2]))
from refine import plans
want=[(m,e) for m,mn,c,e in plans() if mn==6]
got=set(); codes=0; skipped=0
files=sorted(glob.glob('r26_*.out'))
for f in files:
    for line in open(f):
        if 'systems checked=' in line:
            codes+=1
            for g in eval(line.split('systems checked=')[1]): got.add(g)
        if 'skipped' in line: skipped+=1
print('files',files)
print('codes analysed at N=26:',codes,' skipped:',skipped)
print('refined systems:',len(want),' exercised at N=26:',len([w for w in want if w in got]))
print('not exercised:',[w for w in want if w not in got])
print('violations in logs:',sum(open(f).read().count('VIOLATION') for f in files+glob.glob('real_s*.out')))
