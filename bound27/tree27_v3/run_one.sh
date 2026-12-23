#!/bin/bash
# One piece of one layout, single-threaded: writes tree27_v3/<layout>__<piece>.jsonl
cd "$(dirname "$0")/.."
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
PY=${PY:-python3}     # needs numpy, scipy and python-flint
exec nice -n 10 $PY -B refine_part.py run 27 "$1" "$2" tree27_v3 2>> tree27_v3/$(echo "$1" | tr ',' '_')__$2.err
