#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
source "$here/replay-class.sh"
check_serre "$here/wang" CMTransfer
# The interval consumer is optional. No D04 dependency is used by D01.
if test "${WITH_D04:-0}" = 1; then
  mkdir -p "$out/SatoTateElliptic"
  for mod in Defs PeriodInput; do
    (cd "$here/../sato-tate" && lean -j1 -o "$out/SatoTateElliptic/$mod.olean" "SatoTateElliptic/$mod.lean")
  done
  check_serre "$here/interop" IntervalTransfer
fi
