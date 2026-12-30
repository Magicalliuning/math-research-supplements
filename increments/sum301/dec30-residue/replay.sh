#!/usr/bin/env bash
# In a matching Mathlib project run lake env bash /path/to/dec30-residue/replay.sh
set -euo pipefail
cd "$(dirname "$0")"
dir="$(mktemp -d)"
trap 'rm -rf -- "$dir"' EXIT
mkdir -p "$dir/src/OMAStatements" "$dir/src/OMAReductions" "$dir/out"
cp ../OMAStatements/S_oeis_a301743.lean "$dir/src/OMAStatements/"
cp ../OMAReductions/R_oeis_a301743_R1{,_H2_R1}.lean "$dir/src/OMAReductions/"
cp ../Window.lean "$dir/src/OMAReductions/R_oeis_a301743_R1_H2_R1_H2_R1.lean"
cp ResidueEscape.lean AuditResidueEscape.lean "$dir/src/"
modules=(OMAStatements/S_oeis_a301743 OMAReductions/R_oeis_a301743_R1 OMAReductions/R_oeis_a301743_R1_H2_R1 OMAReductions/R_oeis_a301743_R1_H2_R1_H2_R1 ResidueEscape AuditResidueEscape)
if [[ -f SnapshotSlice.lean ]]; then
  cp SnapshotSlice.lean "$dir/src/"
  modules+=(SnapshotSlice)
fi
export LEAN_PATH="$dir/out:${LEAN_PATH:-}"
lean --version
cd "$dir/src"
for f in "${modules[@]}";do
  mkdir -p "$dir/out/$(dirname "$f")"
  lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -R . -o "$dir/out/$f.olean" "$f.lean"
done
