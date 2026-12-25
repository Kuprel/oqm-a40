#!/bin/sh
# Build and kernel-check the whole 27-input proof layer by layer, so that the number of
# Lean processes (and memory) stays bounded: lake itself builds dependencies in parallel
# without a limit. Each layer lists its modules; gen/run_kernel.sh builds one (a no-op if
# it is up to date). Logs in data/build_<layer>.log. Usage: gen/build_all.sh [first layer]
cd "$(dirname "$0")/.."
mods() { for f in "$@"; do [ -f "$f" ] && echo "$f" | sed 's|\.lean$||; s|/|.|g'; done; }
layer() {
  name=$1; jobs=$2; shift 2
  mods "$@" > data/layer_$name.txt
  echo "$name: $(wc -l < data/layer_$name.txt) modules, $jobs at a time"
  xargs -P "$jobs" -n 1 gen/run_kernel.sh < data/layer_$name.txt > data/build_$name.log 2>&1
  bad=$(grep -vc " rc=0 " data/build_$name.log)
  echo "$name: $bad failed"; [ "$bad" = 0 ] || exit 1
}
start=${1:-base}
go=0
for L in base systems entries shapes chunks designsAll trees checks plans final qubit; do
  [ "$L" = "$start" ] && go=1
  [ $go = 1 ] || continue
  case $L in
    base) layer base 1 Bound27/Assembly.lean Bound27/Split.lean Bound27/AllOf.lean ;;
    systems) layer systems 6 Bound27/Data/ITab*.lean Bound27/D23/S*.lean Bound27/D25/S*.lean Bound27/D27/S*.lean ;;
    entries) layer entries 4 Bound27/Data/ITabOK*.lean Bound27/O23/S*.lean Bound27/O25/S*.lean Bound27/O27/S*.lean ;;
    shapes) layer shapes 3 $(ls Bound27/DDes/*.lean | grep -v -e _All -e _C) ;;
    chunks) layer chunks 3 $(ls Bound27/DDes/*_C*.lean) ;;
    designsAll) layer designsAll 3 Bound27/DDes/*_All.lean ;;
    trees) layer trees 3 Bound27/E23.lean Bound27/E25.lean Bound27/E27.lean Bound27/T25.lean Bound27/T27.lean Bound27/Plan26.lean Bound27/Plan28.lean ;;
    checks) layer checks 3 Bound27/K26/*.lean Bound27/K28/*.lean ;;
    plans) layer plans 2 Bound27/PSmall.lean Bound27/P[0-9]*.lean ;;
    final) layer final 1 Bound27/Final.lean ;;
    qubit) layer qubit 1 Bound27/Qubit/FiveQubit.lean ;;
  esac
done
echo all built
