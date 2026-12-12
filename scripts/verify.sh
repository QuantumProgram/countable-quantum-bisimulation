#!/usr/bin/env bash
# Compile the checked development and audit the axioms of its public results.
set -euo pipefail

project_root=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
if command -v lake >/dev/null 2>&1; then
  lake_command=$(command -v lake)
elif [[ -x "$project_root/.tools/lean-4.24.0-linux/bin/lake" ]]; then
  lake_command="$project_root/.tools/lean-4.24.0-linux/bin/lake"
else
  echo 'Install Lean using elan; see README.md.' >&2
  exit 1
fi

mkdir -p "$project_root/verification"
cd "$project_root/formal"
"$lake_command" env lean --version | tee ../verification/toolchain.txt
"$lake_command" build 2>&1 | tee ../verification/lean-build.txt
"$lake_command" env lean Audit.lean 2>&1 | tee ../verification/axioms.txt
python3 "$project_root/scripts/check_axioms.py" ../verification/axioms.txt Audit.lean
