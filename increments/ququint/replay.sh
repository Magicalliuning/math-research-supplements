#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
mkdir -p "$out/OMAStatements" "$out/OMAReductions"
export LEAN_PATH="$out:${LEAN_PATH:-}"
lean --version
for f in OMAStatements/S_two_ququint_maximal_stabilizer_entropy OMAReductions/R_two_ququint_maximal_stabilizer_entropy_R2 Reduction Check "$@"; do
  lean -j1 -R "$PWD" -o "$out/$f.olean" "$f.lean"
done
