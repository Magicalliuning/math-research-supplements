#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1
d=$(mktemp -d)
trap 'rm -f "$d/spans.so"; rmdir "$d"' EXIT
"${CC:-cc}" -std=c11 -O3 -ftrapv -fPIC -shared src/replay_spans.c -o "$d/spans.so"
"${PYTHON:-python3}" -B src/use_spans.py "$d/spans.so" proof/balance_phase1.json proof/balance_phaseBc.json
