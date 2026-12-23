#!/usr/bin/env python3
"""Replay of the 27-input bound. Standard library only.

Reads the certificates (bounds27.jsonl.gz: one system a line, as
[marks, minimum, cap, exclusions, proofs]) and checks two things.

1. Coverage. Every tetrad layout at 27 inputs falls under systems in the
   file. For a singleton root with no direct system this walks the case tree:
   at each node it recomputes the possible further words and the designs
   they lead to (tree.subspaces) and requires a system for every one.
   Designs with the same groups and coset profiles have the same system, so
   one certificate serves them all; but if that node is split again, the
   further words are worked out for each of these designs separately.
2. Identities. Every proof in every system used is an exact integer identity
   (check_bounds.check_system).

Usage: check27.py [file] [-j workers] [--coverage-only]
"""
import os
os.environ['A40_RECOMPUTE'] = '1'      # compute every coset profile here

from collections import Counter
import gzip
import json
import sys
import time
from pathlib import Path

from check_bounds import check_system, require
from coverage import cases, lines
from designs import profiles_of
from split_bounds import block_size
from systems27 import rooted_types, system
from tree import (HITS, merged, pattern_node, patterns, register, root_design, subspaces, tname,
                  unmerged)

N = 27


def applies(marks, cap, case):
    """Does the minimum-four system with these marks and cap cover the layout?"""
    root, others = case
    if marks[0] != root:
        return False
    left = Counter(others)
    left.subtract(unmerged(marks[1:]))
    if any(v < 0 for v in left.values()):
        return False
    return cap is None or sum(lines(b)*v for b, v in left.items()) <= cap


class Coverage:
    def __init__(self, keys):
        self.keys = set(keys)
        self.by_marks = {}
        for key in keys:
            self.by_marks.setdefault(key[0], []).append(key)
        self.used = set()
        self.walked = set()
        self.nodes = set()
        self.classes = {}
        for key in keys:
            if key[1] == 6 and key[2] is None and key[0][0] != 's1' and key[0][0][0] in 'wcpz':
                self.classes.setdefault(self.class_of(key[0]), []).append(key)
        self.layouts = Counter()

    def has(self, marks, minimum, cap, exclude):
        return (tuple(marks), minimum, cap, tuple(exclude)) in self.keys

    def need(self, marks, minimum, cap, exclude):
        key = (tuple(marks), minimum, cap, tuple(exclude))
        require(key in self.keys, f'missing system {key}')
        self.used.add(key)

    def run(self):
        todo = set(cases(N))
        total = len(todo)
        for key in sorted(self.keys, key=repr):
            marks, minimum, cap, exclude = key
            if minimum != 4:
                continue
            require(not exclude and (cap is None or (type(cap) is int and cap >= 0)), 'bad direct system')
            covered = {c for c in todo if applies(marks, cap, c)}
            if covered:
                self.used.add(key)
                todo -= covered
                self.layouts['direct'] += len(covered)
        for root, others in sorted(todo):
            if (root, others) == ('d4', ()):
                # The root's block is the only one. Either some weight-six
                # word avoids that block, and is marked, or none does.
                self.need(('d4', 'w6'), 6, None, ())
                self.need(('d4',), 6, None, ('free6',))
                self.layouts['root in a lone D4'] += 1
            else:
                require(root == 's1', f'layout not covered: {root}, {others}')
                self.singleton(others)
        return total

    def singleton(self, others):
        sites = sum(map(block_size, others))
        base = ('s1',)+merged(others)
        if self.has(base, 6, None, ()):
            self.need(base, 6, None, ())
            self.layouts['singleton root, every block marked'] += 1
            return
        require(all(b in HITS for b in others), f'no meeting patterns for {others}')
        # No weight-six word through the root ...
        if self.has(base, 6, None, ('no6',)):
            self.need(base, 6, None, ('no6',))
        else:
            # ... and then none inside the unmarked sites, or one, which is marked.
            self.need(base, 6, None, ('no6', 'free6'))
            if N+1-1-sites >= 6:
                self.need(base+('w6',), 6, None, ('no6',))
        # Some weight-six word through the root, none meeting a block.
        if 6+sites <= N+1:
            self.walk(('w6',)+merged(others), bool(others))
        # Some weight-six word through the root meets blocks in a given pattern.
        for pat in patterns(others):
            marks, needed = pattern_node(others, pat)
            if needed <= N+1:
                self.walk(marks, False)
        self.layouts['singleton root, case tree'] += 1

    def class_of(self, marks, design=None):
        """What the linear system of a node depends on."""
        dims, rows = design or root_design(marks[0])
        cols = profiles_of(dims, rows)[1]
        return tuple(dims), tuple(marks[1:]), frozenset(tuple(sorted(c.items())) for c in cols)

    def walk(self, marks, free, cls=None):
        """Check the node whose first mark is exactly this design, and all below it."""
        if (marks, free) in self.walked:
            return
        self.walked.add((marks, free))
        found = self.classes.get(cls or self.class_of(marks), [])
        require(len(found) == 1, f'need exactly one system for node {marks}, found {len(found)}')
        key = found[0]
        self.used.add(key)
        self.nodes.add(key)
        # Group sizes and coset profiles agree, so the types may be read from key[0].
        types = rooted_types(system(N, key[0], 6))
        groups = len(root_design(marks[0])[0])
        base = [a for a in types if any(a[groups:-1])] if free else []
        names = set(key[3])
        require(len(names) == len(key[3]), 'repeated exclusion')
        require({tname(a)+'!' for a in base} <= names, f'node {marks} lacks the standing exclusions')
        split = [a for a in types if a not in base and tname(a)+'!' in names]
        require(len(split)+len(base) == len(names), f'unknown exclusion at node {marks}')
        for a in split:
            for dims, rows, left in subspaces(marks, a)[0]:
                rest = merged(left)
                self.walk((register(dims, rows),)+rest, free, self.class_of(('',)+rest, (dims, rows)))


def verify(item):
    key, proofs = item
    marks, minimum, cap, exclude = key
    s = system(N, marks, minimum, exclude)
    return check_system(N, marks, minimum, cap, proofs, s)


def main(argv):
    path = Path(__file__).with_name('bounds27.jsonl.gz')
    workers = 1
    args = [a for a in argv if not a.startswith('-')]
    if '-j' in argv:
        workers = int(argv[argv.index('-j')+1])
        args = [a for a in args if a != argv[argv.index('-j')+1]]
    if args:
        path = Path(args[0])
    certs = {}
    with gzip.open(path, 'rt') as f:
        for line in f:
            marks, minimum, cap, exclude, proofs = json.loads(line)
            key = (tuple(marks), minimum, cap, tuple(exclude))
            require(key not in certs, f'repeated system {key}')
            certs[key] = proofs
    t = time.time()
    cov = Coverage(certs)
    total = cov.run()
    require(cov.used == set(certs), f'{len(set(certs)-cov.used)} systems are not used')
    print(f'n={N}  layouts={total}  systems={len(certs)}  ({round(time.time()-t)} s)')
    for name, count in sorted(cov.layouts.items()):
        print(f'  {count:5}  {name}')
    print(f'  case-tree nodes: {len(cov.walked)} designs under {len(cov.nodes)} systems', flush=True)
    if '--coverage-only' in argv:
        return
    items = sorted(certs.items(), key=repr)
    if workers > 1:
        from multiprocessing import Pool
        with Pool(workers) as pool:
            results = pool.map(verify, items, chunksize=1)
    else:
        results = [verify(item) for item in items]
    print(f'Passed {sum(a for a, _ in results)} identities and '
          f'{sum(b for _, b in results)} integer coefficient comparisons.')


if __name__ == '__main__':
    main(sys.argv[1:])
