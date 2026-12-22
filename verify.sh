#!/bin/sh
set -eu
cd "$(dirname "$0")"
./check-lean.sh
python3 -B totals.py
