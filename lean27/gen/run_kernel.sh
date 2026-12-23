#!/bin/sh
# Build one checked-system module, recording wall time, peak memory and the result.
cd "$(dirname "$0")/.."
out=$(/usr/bin/time -f "%e s %M KB" nice -n 10 lake build "$1" 2>&1)
rc=$?
echo "$1 rc=$rc $(echo "$out" | tail -n 1) $(echo "$out" | grep -E '^error' | head -n 2 | tr '\n' ' ')"
