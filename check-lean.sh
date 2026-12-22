#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake env lean --version
lake build A40
audit=$(lake env lean ProofAudit.lean 2>&1) || { printf '%s\n' "$audit" >&2; exit 1; }
printf '%s\n' "$audit"
count=0
for name in $(awk '/^#print axioms / {print $3}' ProofAudit.lean); do
    expected="'$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
    if ! printf '%s\n' "$audit" | grep -Fxq "$expected"; then
        echo "Unexpected or missing axiom report for $name" >&2
        exit 1
    fi
    count=$((count+1))
done
test "$count" -eq 40
echo "All $count named axiom checks passed."
replay=$(lake env leanchecker -v A40 2>&1) || { printf '%s\n' "$replay" >&2; exit 1; }
printf '%s\n' "$replay"
count=0
for source in A40.lean A40/*.lean; do
    module=$(printf '%s' "${source%.lean}" | tr / .)
    if ! printf '%s\n' "$audit" | grep -Fxq "auditing $module" ||
       ! printf '%s\n' "$replay" | grep -Fxq "replaying $module"; then
        echo "Missing audit or replay for $module" >&2
        exit 1
    fi
    count=$((count+1))
done
echo "Axiom audit and kernel replay passed for all $count A40 modules."
