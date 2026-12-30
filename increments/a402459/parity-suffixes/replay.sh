#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$(python3 -c 'import os;print(os.pathsep.join(os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p))')"
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
export LEAN_NUM_THREADS=1
lean --version
for f in HenselCollapse10000 HenselBandCollapse Pade Valuation IntervalPacking SparseCheck Envelope; do
  case "$f" in
    HenselCollapse10000) src=../hensel-collapse-10000 ;;
    HenselBandCollapse) src=../hensel-band-collapse ;;
    IntervalPacking) src=../precision-intervals ;;
    SparseCheck) src=../sparse-checkpoints ;;
    Envelope) src="$PWD" ;;
    *) src=../valuation-frontier ;;
  esac
  (cd "$src" && lean -j1 -R "$PWD" -o "$out/$f.olean" "$f.lean") | tee "$out/$f.log"
done
for i in 1 2; do
  base="oeis-a402459.R2.H1.R1.H2.R1.H$i.R1"
  ns="OMA.R_oeis_a402459_R2_H1_R1_H2_R1_H${i}_R1"
  cp "$base.lean" "$out/Child$i.lean"
  printf '\n#print axioms %s.main\n' "$ns" >> "$out/Child$i.lean"
  (cd "$out" && lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o "Child$i.olean" "Child$i.lean") | tee "$out/Child$i.log"
  grep -F "'$ns.main' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/Child$i.log" >/dev/null
done
grep -F "'ParityEnvelope.bound' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/Envelope.log" >/dev/null
