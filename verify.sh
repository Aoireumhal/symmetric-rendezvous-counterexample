#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"
export LC_ALL=C

if [[ ${1:-} == --cache || ${1:-} == --ci ]]; then
  imports=$(awk '/^(public )?import (all )?Mathlib\./ {print $NF}' ./*.lean | sort -u)
  # Each import is a Lean module name without embedded whitespace.
  # shellcheck disable=SC2086
  lake exe cache get $imports
elif [[ $# -gt 0 ]]; then
  echo 'Usage: ./verify.sh [--cache|--ci]' >&2
  exit 2
fi

lake env lean --version
lake build CellAllSizes ClassicalFiniteBridge ClassicalOptimize

audit=$(lake env lean Audit.lean) || {
  printf '%s\n' "$audit" >&2
  exit 1
}
printf '%s\n' "$audit"
expected=$(awk '/^#print[[:space:]]+axioms[[:space:]]/ { count++ } END { print count+0 }' Audit.lean)
printf '%s\n' "$audit" | awk -v expected="$expected" '
  /does not depend on any axioms/ { count++; next }
  /depends on axioms: \[/ {
    count++
    line = $0
    sub(/^.*depends on axioms: \[/, "", line)
    sub(/\]$/, "", line)
    n = split(line, axioms, ", ")
    for (i = 1; i <= n; i++)
      if (axioms[i] != "propext" && axioms[i] != "Classical.choice" && axioms[i] != "Quot.sound") {
        print "Unexpected axiom: " axioms[i] > "/dev/stderr"
        bad = 1
      }
    next
  }
  { bad = 1 }
  END { if (bad || expected == 0 || count != expected) exit 1 }
'

if [[ ${1:-} == --ci ]]; then
  exit 0
fi

for source in ./*.lean; do
  module=${source#./}
  module=${module%.lean}
  if [[ $module != Audit ]]; then
    lake env leanchecker --verbose "$module"
  fi
done
