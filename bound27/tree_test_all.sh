#!/bin/bash
# tree_test_all.sh seed workers tag: real codes of length 28, one structure at a time.
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
PY=${PY:-python3}     # needs numpy, scipy and python-flint
for i in $(seq 0 $(($2-1))); do
  nice -n 10 $PY -B tree_test.py 27 $1 $i $2 1 treetest/$3_$i.jsonl 2> treetest/$3_$i.err &
done
wait
cat treetest/$3_*.jsonl | python3 -I -c "
import sys,json,collections
c=collections.Counter(); bad=[]
for l in sys.stdin:
    r=json.loads(l); c['FAILED' if 'FAILED' in r else r.get('outcome') or 'skip: '+r['skip']]+=1
    if 'FAILED' in r: bad.append(r)
print(dict(c)); print(*bad[:10],sep='\n')"
cat treetest/$3_*.err
