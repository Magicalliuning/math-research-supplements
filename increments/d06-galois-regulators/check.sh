#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
: "${LEAN_PATH:?Set LEAN_PATH to the Mathlib library and its compiled dependencies}"
: "${PROOF:?Set PROOF to the absolute Proof directory of regulator-relations-lean}"
out=$(mktemp -d)
echo "Checking with Lean output in $out"
export LEAN_PATH="$out:$LEAN_PATH"
lean --version | grep -F 'version 4.34.1,'
(cd "$PROOF" && sha256sum -c "$here/dependency-sha256.txt")
run_lean() {
  local dir=$1 m=$2
  lean -j1 -R "$dir" -o "$out/$m.olean" "$dir/$m.lean"
}
for m in Regulators FixedCounts Fields; do run_lean "$PROOF" "$m"; done
for m in Defs RealRows RowAudit Separation Pair CoreAudit Ratio RatioAudit; do run_lean src "$m"; done
run_lean src Boundary | tee "$out/boundary.log"
python3 audit.py "$out/boundary.log" GaloisRegulators.rank_hypotheses_essential
case "${1:-export}" in
  core) exit 0 ;;
  export)
    test -n "${LOGDIR:-}" && test -f "$LOGDIR/CheckedLogarithms.olean" || {
      echo 'Set LOGDIR to the directory returned by check-logarithms.sh' >&2
      exit 1
    }
    export LEAN_PATH="$out:$LOGDIR:$LEAN_PATH"
    run_lean src Unconditional
    ;;
  source)
    : "${OAI_LIB:?Set OAI_LIB to the built lib/lean directory containing OAI}"
    export LEAN_PATH="$out:$OAI_LIB:$LEAN_PATH"
    sed 's/^import CheckedLogarithms$/import OAI.NumberTheory.Transcendence.MixedTate.NumericalPeriods/' \
      src/Unconditional.lean > "$out/Unconditional.lean"
    run_lean "$out" Unconditional
    ;;
  *) echo 'use core, export, or source' >&2; exit 2 ;;
esac
run_lean src Audit | tee "$out/audit.log"
run_lean src Finite | tee -a "$out/audit.log"
python3 audit.py "$out/audit.log" OAI.NumberTheory.Transcendence.MixedTate.algebraicIndependent_logarithms \
               GaloisRegulators.galois_pair_regulators_algebraicIndependent_iff \
               GaloisRegulators.galois_pair_regulator_ratio_transcendental_iff \
               GaloisRegulators.finite_galois_regulators_iff \
               GaloisRegulators.galois_pair_regulator_ratio_irrational_iff
