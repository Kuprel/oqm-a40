#!/bin/bash
# One layout: writes tree27/<layout>.jsonl
cd "$(dirname "$0")/.."
PY=${PY:-python3}     # needs numpy, scipy and python-flint
name=$(echo "$1" | tr ',' '_')
exec nice -n 10 $PY -B refine27.py 27 "$1" > tree27/$name.jsonl 2> tree27/$name.err
