"""Summarize tree_test.py logs: codes, checks, and which systems of the trees were reached.

Usage: tree_test_summary.py log.jsonl [...]
"""
from collections import Counter
import json
import sys

from certify27 import systems


def main(paths):
    keys = [(tuple(m), mi, c, tuple(e)) for m, mi, c, e in systems()]
    tree = {k for k in keys if k[1] == 6 and not (k[0][0] == 's1' and not k[3]) and k[0] not in (('d4', 'w6'), ('d4',))}
    by_marks = {}
    for k in tree:
        by_marks.setdefault(k[0], []).append(k)
    outcome, leaves, rows = Counter(), Counter(), Counter()
    reached, ident, least, failed = set(), 0, [], []
    for p in paths:
        for line in open(p):
            r = json.loads(line)
            if 'FAILED' in r:
                failed.append(r)
                continue
            if 'skip' in r:
                outcome['skipped: '+r['skip']] += 1
                continue
            outcome[r['outcome']] += 1
            least.append(int(r['least']))
            for v in r['visited']:
                for k2, x in (v.get('rows') or {}).items():
                    rows[k2] += x
                if not v.get('leaf'):
                    continue
                leaves[v['case']] += 1
                ident += v.get('identities') or 0
                found = by_marks.get(tuple(v['node']), [])
                if v['case'] != 'tree leaf':
                    found = [k for k in found if len(k[3]) == v['exclude']]
                if len(found) == 1:
                    reached.add(found[0])
    print('codes', sum(outcome.values())+len(failed), dict(outcome))
    print('FAILED', len(failed), *failed[:5], sep='\n  ')
    print('leaf checks', sum(leaves.values()), dict(leaves))
    print('rows checked', dict(rows), 'certificate identities reproduced', ident)
    print('smallest coefficient on any code', min(least) if least else None)
    print('tree and sub-case systems reached', len(reached), 'of', len(tree))
    return tree - reached


if __name__ == '__main__':
    left = main(sys.argv[1:])
    print('not reached:', sorted(k[0] for k in left)[:80])
