#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build"
lean --version
if grep -nE '\b(sorry|admit|axiom|unsafe|native_decide)\b' Hierarchy.lean Discovery.lean Descriptions.lean OrderAudit.lean; then
  echo 'Unexpected placeholder, axiom or unchecked declaration' >&2
  exit 1
fi
for name in Hierarchy Discovery Descriptions; do
  lean -DwarningAsError=true -o "$build/$name.olean" "$name.lean"
done
lean -DwarningAsError=true OrderAudit.lean
