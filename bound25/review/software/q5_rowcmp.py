"""Direct comparison: check_bounds.read_row vs. my closed-form rows, every M and T position, plus C."""
from itertools import product
import refine
from check_bounds import expand, read_row
from q5_indep import build, row
plans = list(refine.plans())
for idx in (84, 95, 57, 13, 126, 109):
    marks, minimum, cap, exclude = plans[idx]
    s = refine.system(marks, minimum, exclude)
    sizes, cols = build(marks, minimum, exclude)
    colvals = [cols[ids] for ids in s.columns]
    columns = list(expand(s))
    n = 0
    for pos in product(*(range(d+1) for d in s.sizes)):
        name = ','.join(map(str, pos))
        for kind in 'MT':
            assert read_row(s, columns, cap, kind+name) == row(kind, pos, sizes, colvals), (idx, kind, pos)
            n += 1
    if cap is not None:
        mine = [3*cap*int(all(i == 0 for i in ids)) - int(mz and rw == 4 and any(ids)) for ids, (c, mz, rw) in zip(s.columns, colvals)]
        assert read_row(s, columns, cap, 'C') == mine
    print(idx, marks, 'rows compared', n, 'equal')
