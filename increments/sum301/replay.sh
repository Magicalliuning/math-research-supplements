#!/usr/bin/env bash
# Run with Lean 4.33.1 and the corresponding Mathlib on LEAN_PATH.
set -euo pipefail
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:${LEAN_PATH:-}"
lean --version
for f in OMAStatements/S_oeis_a301743 OMAReductions/R_oeis_a301743_R1 OMAReductions/R_oeis_a301743_R1_H2_R1 Window Audit Transfer Finite AuditFinite OMAReductions/R_oeis_a301743_R1_H2_R2 Shift AuditShift Growth Bridge AuditBridge Absorb PrefixGrowth Actual AuditActual Residue NoTail ResultTail AuditTail Crossings Significant AuditCore Returns ReturnActual AuditReturns Parts AuditParts Combined Dilution Branches Intervals IntervalActual AuditIntervals Propagate Dichotomy AuditDichotomy Marker AuditMarker ResidueClasses LocalTest AuditLocal WordsResidues AuditWords BlockArithmetic EndLifting EndStability EndActual AuditEnds Inventory Opportunities BeforeChoice AuditInventory ProtocolProbe Ordered Certify Seed Stage120 Stage220 Stage304 Stage380 Stage444 Stage500 Stage548 Stage606 Collision Transport TerminalRanks AuditRank RankCases BlockRanks PairRanks Narrow AuditNarrow ZeroOrder CutSync DigitCount ZeroGaps Twice ZeroActual AuditZero SparseCost Quadratic LocalGaps Frequency AuditFrequency ThickFlow RichFailure ArithmeticTrees AuditThick QueueLaw Lookahead AuditLook ZeroCost SlowGrowth AuditSlow MissingEnding ZeroSparse AuditZeroSparse ModDensity AuditModDensity QueueCarry AuditQueueCarry ReverseShift AuditReverseShift WeakMarker AuditWeakMarker TerminalZero AuditTerminalZero SharpFrequency AuditSharpFrequency NonzeroFlow AuditNonzeroFlow QueueBounds AuditQueueBounds UnboundedSig AuditUnboundedSig ModObstructions AuditModObstructions PolyLength AuditPolyLength DivisorSparsity AuditDivisorSparsity ZeroCarries AuditZeroCarries ExactFlow AuditExactFlow ParentChain AuditParentChain LengthVariation AuditLengthVariation ResidueSparsity AuditResidueSparsity NzLengthTradeoff AuditNzLengthTradeoff QueueExposure AuditQueueExposure DigitSumSigBounds AuditDigitSumSigBounds StuckTransfer AuditStuckTransfer Div7Collapse AuditDiv7Collapse Div9AndDualStuck AuditDiv9AndDualStuck ZeroDigitBalance AuditZeroDigitBalance NineDigitFlow AuditNineDigitFlow; do
  mkdir -p "$build/$(dirname "$f")"
  lean -j1 -R "$PWD" -o "$build/$f.olean" "$f.lean"
done
