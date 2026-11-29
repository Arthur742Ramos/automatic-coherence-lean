#!/usr/bin/env bash
set -euo pipefail
bundle=$(cd "$(dirname "$0")" && pwd)
: "${UPSTREAM_MATHLIB_PROJECT:?set this to the exact prepared Mathlib 4.24 checkout}"
: "${REPLAY_OUT:?set this to an empty writable directory outside the source}"
mkdir -p "$REPLAY_OUT"
out=$(cd "$REPLAY_OUT" && pwd)
[[ -z $(ls -A "$out") ]] || { printf 'REPLAY_OUT must be empty\n' >&2; exit 2; }
(cd "$bundle"; sha256sum -c SOURCE_SHA256SUMS >/dev/null)
project=$(cd "$UPSTREAM_MATHLIB_PROJECT" && pwd)
cd "$project"
[[ $(git rev-parse HEAD) = f897ebcf72cd16f89ab4577d0c826cd14afaafc7 ]]
cmp -s lake-manifest.json "$bundle/toolchain-inputs/mathlib-lake-manifest.json"
if [[ -n "${PINNED_UPSTREAM_BUILD_PATH:-}" ]]; then
  LEAN_PATH="$PINNED_UPSTREAM_BUILD_PATH" bash "$bundle/cold.sh" "$bundle" "$out"
else
  LEAN_PATH= lake env bash "$bundle/cold.sh" "$bundle" "$out"
fi
