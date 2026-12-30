#!/usr/bin/env bash
# From a Lean 4.33.1 Mathlib environment.
set -euo pipefail
cd "$(dirname "$0")"
here="$PWD"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:${LEAN_PATH:-}"
mkdir -p "$out/OMAStatements" "$out/OMAReductions"
lean --version
while read -r mod; do
  case "$mod" in
    OMAStatements/*|OMAReductions/*) f="$here/../$mod.lean" ;;
    *) if test -f "$here/$mod.lean"; then f="$here/$mod.lean"; else f="$here/../$mod.lean"; fi ;;
  esac
  cp "$f" "$out/$mod.lean"
  (cd "$out" && lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -R . -o "$mod.olean" "$mod.lean" </dev/null)
done < "$here/order.txt"
