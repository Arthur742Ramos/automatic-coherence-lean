#!/usr/bin/env bash
set -euo pipefail
bundle=$1; out=$2
export LEAN_PATH="$out:${LEAN_PATH:-}"
lean --version | tee "$out/toolchain.log"
grep -F "version 4.24.0, x86_64-unknown-linux-gnu, commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b" "$out/toolchain.log"
while read -r m; do
  f=${m//./\/}
  mkdir -p "$(dirname "$out/$f.olean")"
  printf "BUILD %s\n" "$m"
  lean -j1 --root="$bundle/src" -o "$out/$f.olean" "$bundle/src/$f.lean"
done < "$bundle/MODULE_ORDER"
while read -r m; do
  f=${m//./\/}
  printf "AUDIT %s\n" "$m"
  lean -j1 --root="$bundle/src" "$bundle/src/$f.lean" | tee "$out/$m.log"
  if grep -E "sorryAx|axiom.*unsafe" "$out/$m.log"; then exit 3; fi
done < "$bundle/AUDIT_ORDER"
