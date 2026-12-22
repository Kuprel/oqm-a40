#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
python3 -B -S research/test_blocks.py
python3 -B -S research/check_bounds.py
python3 -B -S research/frontier25.py
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
report=$(lake env lean research/Interval.lean 2>&1) || { printf '%s\n' "$report"; exit 1; }
printf '%s\n' "$report"
printf '%s\n' "$report" | grep -Fxq "'A40.AxisBound.no_increase' depends on axioms: [propext, Classical.choice, Quot.sound]"
