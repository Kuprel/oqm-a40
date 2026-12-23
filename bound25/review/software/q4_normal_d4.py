from itertools import product, permutations
from q5_realcodes import mul, add, herm, span, W, W2
U = set(span([(1,1,1,1)], 4))
orbit = {(0,0,0,0)}
for f in [(1,1,0,0), (1,W,W2,0)]:
    for p in permutations(range(4)):          # any site permutation fixes the tetrad (1,1,1,1)
        for c in (1,2,3):                     # one common scalar on the block
            orbit.add(tuple(mul(c, f[j]) for j in p))
perp = [v for v in product(range(4), repeat=4) if herm((1,1,1,1), v) == 0]
bad = tot = 0; seen = set()
for v in perp:
    if v in seen: continue
    coset = [add(v, u) for u in U]; seen.update(coset)
    mn = min(sum(1 for t in w if t) for w in coset)
    for w in coset:
        if sum(1 for t in w if t) == mn:
            tot += 1; bad += w not in orbit
print('D4 with all site permutations: least-weight vectors', tot, 'not equivalent to (1,1,0,0) or (1,w,w^2,0):', bad)
