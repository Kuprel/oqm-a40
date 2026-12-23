"""Enumerate the possible component sizes and check applicability of each bound."""
from collections import Counter
from math import comb

from split_bounds import block_size


def types(size):
    return sorted(['d'+str(k) for k in range(4, size+1, 2)]
                  + [b for b in ('e5', 'e7') if block_size(b) <= size],
                  key=block_size)


def multisets(room, options):
    yield ()
    for i, kind in enumerate(options):
        if block_size(kind) > room:
            break
        for tail in multisets(room-block_size(kind), options[i:]):
            yield (kind,) + tail


def cases(n):
    if n <= 9:
        yield ('small', ())
        return
    options = types(n+1)
    for root in ['s1'] + options:
        for others in multisets(n+1-block_size(root), options):
            if n == 23 and root == 's1' and not others:
                # Split the tetrad-free case according to a weight-six word.
                yield from ((tag, ()) for tag in ('six-in', 'six-out', 'eight'))
            else:
                yield root, others


def lines(k):
    if k == 'e5':
        return 5
    if k == 'e7':
        return 7
    return comb(block_size(k)//2, 2)


def applies(n, marks, minimum, cap, case):
    root, others = case
    if root == 'small':
        return minimum == (2 if n == 1 else 3) and marks == ('s1',) and cap is None
    if root in ('six-in', 'six-out', 'eight'):
        wanted = {'six-in': (('w6',), 6), 'six-out': (('s1', 'w6'), 6),
                  'eight': (('s1',), 8)}
        return (marks, minimum) == wanted[root] and cap is None
    if minimum != 4 or marks[0] != root:
        return False
    unmarked = Counter(others)
    for kind in marks[1:]:
        if kind in ('r8', 'r16', 'r20'):
            unmarked['d4'] -= block_size(kind)//4
        else:
            unmarked[kind] -= 1
    if any(v < 0 for v in unmarked.values()):
        return False
    return cap is None or sum(lines(b)*v for b, v in unmarked.items()) <= cap
