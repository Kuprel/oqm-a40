"""Try each n=25 plan; record proofs and failures without stopping."""
import json, sys, time
from pathlib import Path
from find_bounds import Search
from find25 import prove
from refine import plans, system

def main(indices, outdir):
    ps = list(plans())
    for j in indices:
        marks, minimum, cap, exclude = ps[j]
        dest = Path(outdir)/f'plan_{j:03}.json'
        if dest.exists():
            continue
        t = time.time()
        s = system(marks, minimum, exclude)
        search = Search(25, marks, minimum, s)
        proofs, failed = [], []
        for sign in (1, -1):
            for k in range(13):
                try:
                    p = search.prove(sign, cap, k) if minimum == 4 else prove(search, sign, k)
                except ArithmeticError:
                    p = None
                if p is None:
                    failed.append([sign, k])
                proofs.append(p)
        dest.write_text(json.dumps(dict(index=j, marks=marks, minimum=minimum, cap=cap, exclude=exclude,
                                        dim=s.dim, failed=failed, seconds=round(time.time()-t, 1),
                                        proofs=proofs), separators=(',', ':')))
        print(j, marks, minimum, cap, exclude, 'dim', s.dim, 'failed', failed, round(time.time()-t, 1), flush=True)

if __name__ == '__main__':
    main([int(x) for x in sys.argv[2:]], sys.argv[1])
