#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1
d=$(mktemp -d)
trap 'rm -f "$d/kernel.so"; rmdir "$d"' EXIT
"${CC:-cc}" -O3 -ftrapv -std=c11 -fPIC -shared src/replay_kernel.c -o "$d/kernel.so"
"${PYTHON:-python3}" -B src/use_kernel.py "$d/kernel.so"
