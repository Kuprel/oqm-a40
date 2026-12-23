"""Grow a case tree by adding weight-six words through the root.

A node is a system whose first mark is a design containing the root and whose
other marks are the tetrad blocks the design does not touch (tree.py). If the
node's system has no certificate, a small set E of word types is found whose
exclusion gives one. Then either no word of a type in E exists outside the
design, which is the certified system, or some word of a type in E exists,
and each way it can sit gives a child node (tree.children).

This file only searches. Which types to exclude is chosen with floating-point
tests and confirmed by the exact search; the replay recomputes the children
and checks the certificates, so nothing here has to be trusted.

Usage: extend.py n marks [free]
"""
import json
import sys
import time

import fastprofiles
from check_bounds import expand
from designs import design
from explore import build
from prover import Prover
from tree import AUTO, children, root_design, tname

_memo = {}


def fast(dims, rows):
    key = (tuple(dims), tuple(rows))
    if key not in _memo:
        _memo[key] = fastprofiles.profiles_of(dims, rows)
    return _memo[key]


def store_profiles(name):
    """Put a design's coset profiles in the cache the systems read."""
    cache = AUTO.with_name('profile_cache')/(name+'.json')
    if cache.exists() or name[0] != 'z':
        return
    dims, cols = fast(*design(name))
    cache.parent.mkdir(exist_ok=True)
    tmp = cache.with_suffix('.tmp%d' % __import__('os').getpid())
    tmp.write_text(json.dumps([list(dims), [sorted(c.items()) for c in cols]]))
    tmp.replace(cache)


def kids(marks, tau):
    result, count = children(marks, tau, fast)
    for k in result:
        store_profiles(k[0])
    return result, count


def save(n, marks, exclude, proofs):
    """Keep the certificate, in the form certify27.py packs."""
    from certify27 import name_of
    key = [list(marks), 6, None, list(exclude)]
    folder = AUTO.with_name('certs%d' % n)
    folder.mkdir(exist_ok=True)
    dest = folder/(name_of(key)+'.json')
    tmp = dest.with_suffix('.tmp%d' % __import__('os').getpid())
    tmp.write_text(json.dumps(key+[proofs], separators=(',', ':')))
    tmp.replace(dest)


def certifies(n, marks, exclude, parent=None):
    """Exact search for the system with these exclusions; the certificate is saved."""
    s = build(n, marks, 6, tuple(exclude))
    if parent is not None and exclude:
        index = {c: j for j, c in enumerate(parent.sys.columns)}
        p = Prover(n, marks, 6, s, parent=parent, keep=[index[c] for c in s.columns])
    elif parent is not None:
        p = parent
    else:
        p = Prover(n, marks, 6, s)
    proofs = p.certificate(None)
    if proofs is not None:
        save(n, marks, exclude, proofs)
    return proofs is not None, s.dim


class Screen:
    """Floating-point tests of one system with different sets of columns removed."""

    def __init__(self, n, marks):
        self.n, self.marks = n, marks
        self.sys = build(n, marks, 6, ())
        self.prover = Prover(n, marks, 6, self.sys)
        self.cols = list(expand(self.sys))
        self.order = [(sg, k) for k in range(n//2, -1, -1) for sg in (-1, 1)]
        self.groups = len(root_design(marks[0])[0])
        self.quick = 4

    def types(self):
        """Types of weight-six words through the root outside the marked subcode."""
        return sorted({a for j, col in enumerate(self.cols) if not self.sys.unit[j]
                       for a, v in col if v and a[0] and sum(a) == 6})

    def block_types(self):
        return [a for a in self.types() if any(a[self.groups:-1])]

    def banned(self, types):
        types = set(types)
        return [j for j, col in enumerate(self.cols)
                if not self.sys.unit[j] and any(v and a in types for a, v in col)]

    def passes(self, types):
        """Do the targets that usually fail have nonnegative minimum without these word types?"""
        p = self.prover
        if p.determined:
            return True
        model = p.reduced(None)
        banned = self.banned(types)
        for sg, k in list(self.order)[:self.quick]:
            status, value, _ = model.solve(p.scaled(sg, k), banned)
            if status == 'unbounded':        # no code at all has these properties
                return True
            if status != 'ok' or not value > -1e-7:
                self.order.remove((sg, k))
                self.order.insert(0, (sg, k))
                return False
        return True


def choose(screen, base, log):
    """Word types to exclude besides base so that the screen passes, or None."""
    marks = screen.marks
    types = [a for a in screen.types() if a not in base]
    if not screen.passes(list(base)+types):
        return None
    # One type alone, preferring words that add few new sites.
    for a in sorted(types, key=lambda a: (a[-1], a)):
        ok = screen.passes(list(base)+[a])
        log(dict(marks=marks, only=tname(a), screen=ok))
        if ok:
            return [a]
    # Release exclusions one at a time while the screen still passes.
    choice = list(types)
    for a in sorted(types, key=lambda a: (-a[-1], a)):
        trial = [b for b in choice if b != a]
        ok = screen.passes(list(base)+trial)
        log(dict(marks=marks, release=tname(a), screen=ok))
        if ok:
            choice = trial
    return choice


def grow(n, marks, log, depth=0, limit=4, free=False, done=None):
    """free: by hypothesis no weight-six word through the root meets a block."""
    done = {} if done is None else done
    key = (marks, free)
    if key in done:
        log(dict(node=marks, depth=depth, free=free, repeat=True, ok=done[key]))
        return done[key]
    t = time.time()
    screen = Screen(n, marks)
    dim = screen.sys.dim
    base = screen.block_types() if free else []

    def exact(extra):
        names = [tname(a)+'!' for a in list(base)+list(extra)]
        ok, d = certifies(n, marks, tuple(names), screen.prover)
        if ok:
            log(dict(node=marks, depth=depth, free=free, dim=d, ok=True,
                     system=dict(marks=marks, minimum=6, exclude=names),
                     split=[tname(a) for a in extra], seconds=round(time.time()-t, 1)))
        return ok

    def finish(ok, reason=None):
        if not ok:
            log(dict(node=marks, depth=depth, free=free, dim=dim, ok=False, reason=reason))
        done[key] = ok
        return ok

    if screen.passes(base) and exact([]):
        return finish(True)
    if depth >= limit:
        return finish(False, 'depth limit')
    excl = None
    for attempt in range(2):
        excl = choose(screen, base, log)
        if excl is None or exact(excl):
            break
        # The quick screen was too generous: test every target from now on.
        log(dict(node=marks, depth=depth, note='screen passed but exact search failed',
                 choice=[tname(a) for a in excl]))
        screen.quick = len(screen.order)
        excl = None
    if excl is None:
        every = [a for a in screen.types() if a not in base]
        if exact(every):
            excl = every
        else:
            return finish(False, 'fails even with no further word through the root')
    del screen
    good = True
    for a in excl:
        found, count = kids(marks, a)
        log(dict(node=marks, depth=depth, type=tname(a), placements=count, children=found))
        for kid in found:
            good &= grow(n, kid, log, depth+1, limit, free, done)
    done[key] = good
    return good


if __name__ == '__main__':
    n = int(sys.argv[1])
    marks = tuple(sys.argv[2].split(','))
    free = len(sys.argv) > 3 and sys.argv[3] == 'free'

    def log(row):
        print(json.dumps(row), flush=True)
    print(json.dumps(dict(root=marks, free=free, complete=grow(n, marks, log, free=free))), flush=True)
