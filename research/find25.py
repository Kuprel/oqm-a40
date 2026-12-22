"""Generate the additional n=25 proof. Exact replay is in refine.py."""
from pathlib import Path
from random import Random
import argparse
import gzip
import json

from find_bounds import Mat, Search, exact, linprog, np
from refine import plans, system


def prove(p,sign,k):
    """Rescale the target if a small basic variable is lost to LP tolerances."""
    goal=p.sys.coefficient(sign,k)
    if p.basis is None:
        return exact(goal,p.eqs,[],[],[])
    h=p.proj/np.maximum(abs(p.proj).max(1),1)[:,None]
    y=np.array((Mat([goal])*p.basis).tolist()[0],float)
    if not max(abs(y)):
        return exact(goal,p.eqs,p.names,p.rows,[])
    y/=max(abs(y))
    for seed in (None,0,1,2):
        rng=Random(seed if seed is not None else 0)
        cost=np.ones(len(h)) if seed is None else [rng.uniform(.5,2) for _ in h]
        for peak in (1e5,1,1e7,1e3):
            for method in ('highs-ds','highs-ipm'):
                res=linprog(cost,A_eq=h.T,b_eq=y*peak,method=method,
                            options={'primal_feasibility_tolerance':1e-9,
                                     'dual_feasibility_tolerance':1e-9})
                if not res.success:
                    continue
                support=[i for i,x in enumerate(res.x) if x>1e-11]
                proof=exact(goal,p.eqs,p.names,p.rows,support)
                if proof:
                    return proof
    raise ArithmeticError(f'No identity for {p.key}, {sign}, k={k}')


def generate(dest):
    with dest.open('xb') as file, gzip.GzipFile(filename='',mode='wb',fileobj=file,mtime=0) as out:
        for j,(marks,minimum,cap,exclude) in enumerate(plans()):
            s=system(marks,minimum,exclude)
            print(j+1,marks,exclude,s.dim,flush=True)
            search=Search(25,marks,minimum,s)
            if minimum==4:
                proofs=search.certificate(cap)[-1]
            else:
                proofs=[prove(search,sign,k) for sign in (1,-1) for k in range(13)]
            row=[marks,minimum,cap,exclude,proofs]
            out.write((json.dumps(row,separators=(',',':'))+'\n').encode())


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('output',type=Path,help='new gzip-compressed JSON lines file')
    generate(ap.parse_args().output)
