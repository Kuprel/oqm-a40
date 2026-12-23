"""Search for minimum-four systems that cover the tetrad layouts at n inputs.

For each layout (type of the root's component, multiset of the other
components) the search marks the root's component and some of the others,
and asks whether every target coefficient has a certificate, first with no
bound on the unmarked tetrads and then with a cap on their number. A layout
for which even marking every component fails is reported as residual.

This only finds the list. The certificates are produced and replayed
separately.
"""
from collections import Counter
from itertools import combinations
import json
import sys
import time

from coverage import cases, lines
from prover import Prover
from split_bounds import System, block_size

MERGE = {'d4': 'r', 'd6': 'u', 'e5': 'v'}
KIND = {v: k for k, v in MERGE.items()}


def merged(blocks):
    """Marks for a multiset of non-root blocks. Equal small blocks share a group."""
    out = []
    for kind, k in sorted(Counter(blocks).items(), key=lambda t: (block_size(t[0]), t[0])):
        if k > 1 and kind in MERGE:
            out.append(MERGE[kind]+str(k*block_size(kind)))
        else:
            out += [kind]*k
    return tuple(out)


def unmerged(marks):
    """The multiset of blocks named by the non-root marks."""
    out = Counter()
    for name in marks:
        if name[0] in KIND:
            kind = KIND[name[0]]
            out[kind] += block_size(name)//block_size(kind)
        else:
            out[name] += 1
    return out


def unmarked_lines(marks, case):
    """Tetrads outside the marked blocks, or None if the marks do not fit."""
    root, others = case
    if marks[0] != root:
        return None
    left = Counter(others)
    left.subtract(unmerged(marks[1:]))
    if any(v < 0 for v in left.values()):
        return None
    return sum(lines(b)*v for b, v in left.items())


def applies(marks, cap, case):
    h = unmarked_lines(marks, case)
    return h is not None and (cap is None or h <= cap)


def submultisets(others):
    seen = set()
    for r in range(len(others)+1):
        for pick in combinations(range(len(others)), r):
            s = tuple(others[i] for i in pick)
            if s not in seen:
                seen.add(s)
                yield s


def search(n, root, log):
    todo = sorted((c for c in cases(n) if c[0] == root),
                  key=lambda c: (len(c[1]), sum(map(block_size, c[1])), c[1]))
    left = set(todo)
    plans, residual = [], []
    provers, known = {}, {}

    def certifies(marks, cap):
        key = (marks, cap)
        if key not in known:
            if marks not in provers:
                provers[marks] = Prover(n, marks)
            # A certificate without a cap also works with any cap, and one
            # with a cap works with every smaller cap.
            if any(m == marks and v and (c is None or (cap is not None and c >= cap))
                   for (m, c), v in known.items()):
                known[key] = True
            elif any(m == marks and not v and c is not None and (cap is None or c <= cap)
                     for (m, c), v in known.items()):
                known[key] = False
            else:
                t = time.time()
                bad = provers[marks].failures(cap, first_only=True)
                known[key] = not bad
                note = [provers[marks].note.get((sg, k, cap), '') for sg, k in bad[:1]]
                log(dict(tried=marks, cap=cap, dim=provers[marks].sys.dim, ok=not bad,
                         first_failure=bad[:1], note=note, repairs=provers[marks].repairs,
                         seconds=round(time.time()-t, 1)))
        return known[key]

    for case in todo:
        if case not in left:
            continue
        _, others = case
        subs = sorted(submultisets(others),
                      key=lambda s: (len(s), -sum(map(block_size, s)), s))
        for s in subs:
            marks = (root,)+merged(s)
            h = unmarked_lines(marks, case)
            cap = None
            if not certifies(marks, None):
                if not certifies(marks, h):
                    continue
                cap = h
                more = sorted({unmarked_lines(marks, c) for c in left
                               if unmarked_lines(marks, c) is not None} - {None})
                for c in more:
                    if c > cap:
                        if certifies(marks, c):
                            cap = c
                        else:
                            break
            covered = {c for c in left if applies(marks, cap, c)}
            left -= covered
            plans.append([list(marks), cap])
            log(dict(plan=marks, cap=cap, covers=len(covered), left=len(left)))
            break
        else:
            # Last resort: every block marked, each in its own group.
            marks = (root,)+tuple(sorted(others, key=lambda b: (block_size(b), b)))
            positions = 1
            for b in others:
                positions *= block_size(b)+1
            # Separate groups multiply the number of rows; skip when too many.
            if marks != (root,)+merged(others) and positions <= 4000 and certifies(marks, 0):
                covered = {c for c in left if applies(marks, 0, c)}
                left -= covered
                plans.append([list(marks), 0])
                log(dict(plan=marks, cap=0, covers=len(covered), left=len(left), separate=True))
            else:
                residual.append(case)
                left.discard(case)
                log(dict(residual=case))
    return plans, residual


if __name__ == '__main__':
    n, root, dest = int(sys.argv[1]), sys.argv[2], sys.argv[3]
    with open(dest+'.log', 'a') as f:
        def log(row):
            f.write(json.dumps(row)+'\n')
            f.flush()
        plans, residual = search(n, root, log)
    with open(dest+'.json', 'w') as f:
        json.dump(dict(n=n, root=root, plans=plans, residual=residual), f)
