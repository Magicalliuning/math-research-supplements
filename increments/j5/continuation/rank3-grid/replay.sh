#!/usr/bin/env bash
# Run from the checkout, supplying the authors' unmodified public data file.
set -euo pipefail
test "$#" -ge 1 || { echo 'usage: bash replay.sh /path/to/multipliers.py [--sources-only]' >&2; exit 64; }
table="$(realpath "$1")"
cd "$(dirname "$0")"
hasher=(sha256sum)
if ! command -v sha256sum >/dev/null; then hasher=(shasum -a 256); fi
"${hasher[@]}" -c SHA256SUMS
dir="$(mktemp -d)"
trap 'rm -rf -- "$dir"' EXIT
export LEAN_NUM_THREADS=1
export LEAN_PATH="$dir${LEAN_PATH:+:$LEAN_PATH}"
if [[ ${2:-} != --sources-only ]]; then lean --version; fi
while read -r digest file; do
  name="$(basename "$file" .lean)"
  if [[ "$file" =~ ^@(raw|packed)/PrefixesSixK([236])Corners([01])\.lean$ ]]; then
    mode=${BASH_REMATCH[1]}
    rank=${BASH_REMATCH[2]}
    part=${BASH_REMATCH[3]}
    python3 -I rebuild_vertices.py "$table" "$dir/PrefixesSixK${rank}Entries.lean" "$rank" "$part" "$dir/$name.raw"
    if [[ "$mode" = packed ]]; then
      python3 -I pack_literals.py "$dir/$name.raw" "$dir/$name.lean"
    else
      mv "$dir/$name.raw" "$dir/$name.lean"
    fi
  else
    cp "$file" "$dir/$name.lean"
  fi
  printf '%s  %s\n' "$digest" "$dir/$name.lean" | "${hasher[@]}" -c -
  if [[ ${2:-} = --sources-only ]]; then continue; fi
  (
    cd "$dir"
    echo "Building $name"
    lean -j1 -s 32768 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$name.olean" "$name.lean" </dev/null
    echo "Replaying $name"
    leanchecker --verbose "$name" </dev/null
  )
done < sources.sha256
