"""Exploration only: do the n=25 refinements still certify at n=27?"""
import sys, time
from check_bounds import expand
from find_bounds import Search
from find25 import prove
from split_bounds import System

def system(n, marks, minimum, exclude):
    s = System(n, marks, minimum)
    def forbidden(a):
        if not a[0] or sum(a) != 6:
            return False
        return {'no6': True, 'unpaired': a[1] == 1, 'avoid': len(a) > 2 and a[2] > 0}[exclude]
    keep = list(range(s.dim))
    if exclude:
        keep = [j for j, col in enumerate(expand(s)) if not any(forbidden(a) for a, v in col if v)]
    keep.sort(key=lambda i: -min(w for (_, w), mult in s.weights[i].items() if mult))
    for name in ('columns', 'weights', 'unit', 'a4'):
        v = getattr(s, name)
        setattr(s, name, [v[j] for j in keep])
    s.dim = len(keep)
    return s

def attempt(n, marks, minimum, exclude, cap=None):
    t = time.time()
    s = system(n, marks, minimum, exclude) if minimum != 4 else System(n, marks, 4)
    search = Search(n, marks, minimum, s)
    failed = []
    for sign in (1, -1):
        for k in range(n//2+1):
            try:
                p = search.prove(sign, cap, k) if minimum == 4 else prove(search, sign, k)
            except ArithmeticError:
                p = None
            if p is None:
                failed.append((sign, k))
    print(n, marks, minimum, exclude, cap, 'dim', s.dim, 'failed', failed, round(time.time()-t, 1), flush=True)
    return failed

if __name__ == '__main__':
    n = int(sys.argv[1])
    for marks, minimum, exclude in [(('s1',), 6, 'no6'), (('w6',), 6, 'unpaired'), (('p10',), 6, '')]:
        attempt(n, marks, minimum, exclude)
