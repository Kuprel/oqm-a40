"""Systems with some word types excluded. Standard library only.

An exclusion removes every column (coset type of the marked subcode) that
contains a word of the named kind, so the system then describes only codes
with no such word outside... see the names below. A word is given by its
weights on the groups of sites: root first, unmarked sites last.

  no6     weight six through the root
  free6   weight six lying wholly in the unmarked sites
  tA.B.C  exactly these weights on the groups

A name ending in '!' leaves the marked subcode itself alone: the design may
contain such words, and the hypothesis is that no further one exists.
"""
from check_bounds import expand
from split_bounds import System

NAMED = {
    'no6': lambda a: bool(a[0]) and sum(a) == 6,
    'free6': lambda a: sum(a) == 6 and a[-1] == 6,
}


def test(name):
    if name in NAMED:
        return NAMED[name]
    if name[0] == 't' and name[1:].replace('.', '').isdigit():
        want = tuple(map(int, name[1:].split('.') if '.' in name else name[1:]))
        return lambda a: a == want
    raise KeyError(name)


def system(n, marks, minimum, exclude=()):
    s = System(n, tuple(marks), minimum)
    if exclude:
        own = [e.endswith('!') for e in exclude]
        tests = [test(e.rstrip('!')) for e in exclude]
        keep = [j for j, col in enumerate(expand(s))
                if not any(t(a) for a, v in col if v for t, o in zip(tests, own)
                           if not (o and s.unit[j]))]
        for name in ('columns', 'weights', 'unit', 'a4'):
            v = getattr(s, name)
            setattr(s, name, [v[j] for j in keep])
        s.dim = len(keep)
    return s


def rooted_types(s):
    """Types of weight-six words through the root outside the marked subcode."""
    return sorted({a for j, col in enumerate(expand(s)) if not s.unit[j]
                   for a, v in col if v and a[0] and sum(a) == 6})
