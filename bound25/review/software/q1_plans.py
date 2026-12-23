import json, sys
from collections import Counter
from pathlib import Path
from coverage import cases, applies, lines
from split_bounds import block_size
import refine

cs = list(cases(25))
print('cases', len(cs), 'distinct', len(set(cs)))
# independent enumeration of layouts
def bs(t): return int(t[1:])
types = sorted(['d%d'%k for k in range(4,27,2)]+['e5','e7'], key=bs)
def ms(room, opts):
    yield ()
    for i,t in enumerate(opts):
        if bs(t) <= room:
            for tail in ms(room-bs(t), opts[i:]):
                yield (t,)+tail
mine = set()
for root in ['s1']+types:
    for o in ms(26-bs(root), types):
        mine.add((root, tuple(sorted(o, key=lambda t:(bs(t),t)))))
norm = {(r, tuple(sorted(o, key=lambda t:(bs(t),t)))) for r,o in cs}
print('independent count', len(mine), 'equal', mine == norm)

layouts = json.loads(Path('layouts25.json').read_text())
print('layout rows', len(layouts))
todo = set(cs)
assign = {}
for idx,(marks,cap) in enumerate(layouts):
    marks = tuple(marks)
    cov = {c for c in todo if applies(25, marks, 4, cap, c)}
    # independent applicability check
    for c in cov:
        root, others = c
        assert marks[0] == root, (marks, c)
        need = Counter()
        for k in marks[1:]:
            if k[0] == 'r': need['d4'] += int(k[1:])//4
            else: need[k] += 1
        have = Counter(others)
        assert all(have[k] >= v for k,v in need.items()), (marks, c)
        left = have - need
        nl = 0
        for k,v in left.items():
            if k == 'e5': nl += 5*v
            elif k == 'e7': nl += 7*v
            else:
                p = int(k[1:])//2
                nl += v*p*(p-1)//2
        assert cap is None or nl <= cap, (marks, cap, c, nl)
        # sites fit
        assert sum(bs(k) for k in marks) <= 26
        assign[c] = idx
    todo -= cov
print('covered by min-4:', len(assign), 'residual:', len(todo))
print('residual roots:', Counter(r for r,_ in todo))
# rooted-in-tetrad all covered?
print('uncovered with root != s1:', [c for c in todo if c[0] != 's1'])
tot = 0
for root, others in sorted(todo):
    sysl = list(refine.refine(others))
    tot += len(sysl)
    print(others, '->', sysl)
print('refined systems', tot)
pl = list(refine.plans())
print('plans', len(pl), Counter(p[1] for p in pl))
# s1-rooted layouts covered by min-4
s1cov = sorted(c for c in assign if c[0]=='s1')
print('s1-rooted layouts covered by min-4 systems:', len(s1cov))
# number of cases covered per layout
cnt = Counter(assign.values())
print('min cases per min-4 system', min(cnt.values()), 'systems used', len(cnt))
