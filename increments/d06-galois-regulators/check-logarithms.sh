#!/usr/bin/env bash
# Run in a new directory containing KernelImport.lean.
set -eu -o pipefail
: "${LEAN_PATH:?Use a clean Mathlib build with its dependencies}"
: "${PARSER_ROOT:?Use leanprover/lean4export at 076e8e57}"
: "${SOLUTION:?Path to the uncompressed ComplexLogarithms.solution.ndjson}"
lean --version | grep -F 'version 4.34.1,'
printf '%s  %s\n' 2a0d61e55e74b4db84b2a4803384fc4fc0654ffc3912e96d6af113aa0e8462c9 "$SOLUTION" | sha256sum -c -
printf '%s  %s\n' 1f943b5cc776eece6d528937b976509c8bd57d10bc69a39b1c119bfb6d664286 "$PARSER_ROOT/Export/Parse.lean" | sha256sum -c -
out=$(mktemp -d)
mkdir -p "$out/Export"
export LEAN_PATH="$out:$LEAN_PATH"
lean -j1 -R "$PARSER_ROOT" -o "$out/Export/Parse.olean" -c "$out/Parse.c" "$PARSER_ROOT/Export/Parse.lean"
lean -j1 -o "$out/KernelImport.olean" -c "$out/KernelImport.c" KernelImport.lean
leanc -O2 -c "$out/Parse.c" -o "$out/Parse.o"
leanc -O2 -c "$out/KernelImport.c" -o "$out/KernelImport.o"
leanc -o "$out/KernelImport" "$out/KernelImport.o" "$out/Parse.o"
"$out/KernelImport" "$SOLUTION" "$out/CheckedLogarithms.olean"
echo "$out"
