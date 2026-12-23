#!/bin/bash
# After the last case trees: list the systems, certify any without a certificate, pack, replay.
set -e
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
PY=${PY:-python3}     # needs numpy, scipy and python-flint
python3 -B certify27.py list
python3 -I -c "
import json,hashlib,os
t=json.load(open('certs27/systems.json'))
nm=lambda k: hashlib.sha1(json.dumps(k).encode()).hexdigest()[:16]
idx=[j for j,k in enumerate(t) if not os.path.exists('certs27/'+nm(k)+'.json')]
open('certs27_todo.txt','w').write(''.join(f'{j}/{len(t)}\n' for j in idx)); print(len(idx),'without certificate')"
xargs -r -a certs27_todo.txt -P 8 -n 1 ./certify_one.sh
grep -h failed certlogs/*.log && exit 1 || true
python3 -B certify27.py pack
sha256sum bounds27.jsonl.gz
# Standard library only: the system python3 has no numpy.
( date; time nice -n 10 python3 -B check27.py bounds27.jsonl.gz -j 16; date ) > replay27.log 2>&1
cat replay27.log
