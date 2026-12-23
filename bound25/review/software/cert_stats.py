import gzip, json
from collections import Counter
import refine
rows = [json.loads(l) for l in gzip.open('bounds25.jsonl.gz','rt')]
plans = list(refine.plans())
print(len(rows), len(plans))
kinds = Counter(); negM = 0; maxd = 0; usesC = []; nproofs = Counter(); lens = Counter()
extra = Counter()
for i,(r,p) in enumerate(zip(rows, plans)):
    assert r[:4] == [list(p[0]), p[1], p[2], p[3]]
    extra[len(r)] += 1
    nproofs[len(r[4])] += 1
    c = 0
    for pr in r[4]:
        maxd = max(maxd, len(str(pr[0])))
        for name, mult in pr[1:]:
            kinds[name[0]] += 1
            if name[0] == 'M' and mult < 0: negM += 1
            if name[0] != 'M' and mult <= 0: print('nonpositive non-M', i, name, mult)
            if name == 'C': c += 1
    if c: usesC.append((i, p[0], p[2], c))
    if p[2] is not None and not c: print('cap declared but C unused:', i, p[0], p[2])
print('row lengths', extra, 'proofs per system', nproofs)
print('row kinds', kinds, 'negative M multipliers', negM, 'max digits of d', maxd)
print('systems using C:', len(usesC))
for u in usesC: print('  ', u)
print(rows[83][:4], len(rows[83][4]), rows[83][4][0][:6])
