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
lake build CellAllSizes ClassicalFiniteBridge ClassicalOptimize FiniteGain LongSupport

audit=$(lake env lean Audit.lean) || {
  printf '%s\n' "$audit" >&2
  exit 1
}
printf '%s\n' "$audit"
# A long declaration name can cause Lean to wrap its axiom list across lines.
printf '%s\n' "$audit" | python3 -c '
import re
import sys
from pathlib import Path

expected = re.findall(r"^#print axioms (\S+)$", Path("Audit.lean").read_text(), re.M)
output = sys.stdin.read()
pattern = re.compile(r"\x27([^\x27]+)\x27 (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])")
found = []
for match in pattern.finditer(output):
    found.append(match[1])
    dependencies = {name.strip() for name in (match[2] or "").split(",") if name.strip()}
    unexpected = dependencies - {"propext", "Classical.choice", "Quot.sound"}
    if unexpected:
        sys.exit(f"{match[1]} has unexpected axioms: {sorted(unexpected)}")
if not expected or sorted(found) != sorted(expected) or pattern.sub("", output).strip():
    sys.exit("Lean audit output differs from the declarations in Audit.lean")
print(f"PASS: {len(found)} declarations audited")
'

python3 -B long-period/verify_routes.py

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
