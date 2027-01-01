#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build"
lean --version
files=(Hierarchy ObservedSplit ProfileCount SplitCost SplitLimits SplitWitness ObservedAudit)
for name in "${files[@]}"; do
  if grep -nE '\b(sorry|admit|axiom|unsafe|native_decide|bv_decide)\b' "$name.lean"; then
    echo "Unexpected placeholder, axiom or unchecked declaration in $name" >&2
    exit 1
  fi
  lean -DwarningAsError=true -o "$build/$name.olean" "$name.lean"
done
python3 split_search.py > "$build/examples.json"
diff -u split_search_results.json "$build/examples.json"
echo "Reproduced the exhaustive search and permutation controls."
