#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset LEAN_PATH LEAN_SRC_PATH
version=$(lake env lean --version)
case "$version" in
  'Lean (version 4.33.1,'*) ;;
  *) printf 'Expected Lean 4.33.1. Found %s\n' "$version" >&2; exit 1 ;;
esac
printf '%s\n' "$version"
lake build Problem5.Paper Problem5.Solution
lake env lean Verify.lean
lake env leanchecker --fresh Problem5.Paper
printf '%s\n' 'Verified the 28-node separation in a fresh Lean kernel.'
