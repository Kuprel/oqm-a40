#!/bin/bash
# Certify one system of certs27/systems.json, single-threaded.
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
PY=${PY:-python3}     # needs numpy, scipy and python-flint
n=$(echo "$1" | tr '/' '_')
exec nice -n 10 $PY -B certify27.py run "$1" > certlogs/$n.log 2> certlogs/$n.err
