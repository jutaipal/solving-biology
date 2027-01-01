#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
lean --version
if grep -nE '\b(sorry|admit|axiom|unsafe|native_decide)\b' Hierarchy.lean Audit.lean; then
  echo 'Unexpected placeholder, axiom or unchecked declaration' >&2
  exit 1
fi
lean -DwarningAsError=true -o "$build/Hierarchy.olean" Hierarchy.lean
LEAN_PATH="$build" lean -DwarningAsError=true Audit.lean
