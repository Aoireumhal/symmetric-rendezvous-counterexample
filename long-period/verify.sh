#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for check in verify_routes verify_menu classical_benchmark coefficients audit_exact second_order; do
  python3 -B "$check.py"
done
