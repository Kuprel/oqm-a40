"""Exploration: try a system with named exclusions and show why it fails."""
import sys, time
from check_bounds import expand
from prover import Prover
from split_bounds import System
import systems27
from witness import show

# A word is given by its weights on the groups of sites (root first, rest last).
FORBID = {
    'no6': lambda a: a[0] and sum(a) == 6,            # weight six through the root
    'unpaired': lambda a: a[0] and sum(a) == 6 and a[1] == 1,
    'avoid': lambda a: a[0] and sum(a) == 6 and a[2] > 0,
    'free6': lambda a: sum(a) == 6 and a[-1] == 6,    # weight six inside the unmarked sites
    'any6': lambda a: sum(a) == 6,                    # any word of weight six
    'off6': lambda a: not a[0] and sum(a) == 6,       # weight six not through the root
}


def forbid(name):
    """A named test, or t<digits>: exactly these weights on the groups of sites."""
    if name in FORBID:
        return FORBID[name]
    if name[0] == 't' and name[1:].replace('.', '').isdigit():
        want = tuple(map(int, name[1:].split('.') if '.' in name else name[1:]))
        return lambda a: a == want
    raise KeyError(name)


def build(n, marks, minimum, exclude=()):
    """The system with the named exclusions. Names used in proofs live in systems27.py."""
    known = [e for e in exclude if e.rstrip('!') in FORBID and e.rstrip('!') not in systems27.NAMED]
    if not known:
        return systems27.system(n, marks, minimum, exclude)
    s = System(n, marks, minimum)
    own = [e.endswith('!') for e in exclude]
    tests = [forbid(e.rstrip('!')) for e in exclude]
    keep = [j for j, col in enumerate(expand(s))
            if not any(t(a) for a, v in col if v for t, o in zip(tests, own)
                       if not (o and s.unit[j]))]
    for name in ('columns', 'weights', 'unit', 'a4'):
        v = getattr(s, name)
        setattr(s, name, [v[j] for j in keep])
    s.dim = len(keep)
    return s


def attempt(n, marks, minimum, cap=None, exclude=(), witness=1):
    t = time.time()
    s = build(n, marks, minimum, exclude)
    p = Prover(n, marks, minimum, s)
    bad = p.failures(cap)
    print(n, marks, 'min', minimum, 'cap', cap, 'excl', exclude, 'dim', s.dim, 'failed', bad,
          'repairs', p.repairs, round(time.time()-t, 1), flush=True)
    for sg, k in bad[:witness]:
        show(p, sg, k, cap)
    return bad


if __name__ == '__main__':
    n = int(sys.argv[1])
    for spec in sys.argv[2:]:
        parts = spec.split('/')
        marks = tuple(parts[0].split(','))
        minimum = int(parts[1])
        cap = None if parts[2] in ('', 'None') else int(parts[2])
        exclude = tuple(x for x in parts[3].split(',') if x) if len(parts) > 3 else ()
        attempt(n, marks, minimum, cap, exclude)
