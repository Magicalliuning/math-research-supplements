#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
mkdir -p "$build"/{F382,GudermannPairs}
export LEAN_PATH="$build:$(lake env printenv LEAN_PATH)"
lean --version
for mod in F382/UpstreamExp F382/Hilbert7 F382/Mathoverflow503219 F382/Mathoverflow516043 ExpCheck ExponentialInputs B06 F382/Upstream F382/PeriodComparison F382/BetaIntegral F382/CurvePeriodsPi F382/CurvePeriodsFermat F382/IrrationalityMeasure F382/GammaQuarterMeasure F382/AxiomsCheck F382/Doubling GudermannPairs/Defs GudermannPairs/Rank GudermannPairs/Classification GudermannPairs/Consequences GudermannPairs/ExpExample; do
  echo "Checking $mod"
  lean -j1 -M8192 -DautoImplicit=false -DrelaxedAutoImplicit=false -R . "$mod.lean" -o "$build/$mod.olean" 2>&1 | tee "$build/log"
  python3 - "$mod.lean" "$build/log" <<'PY'
import re, sys
source, log = (open(p).read() for p in sys.argv[1:])
expected = re.findall(r"(?m)^#print axioms (\S+)", source)
actual = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log)
if len(expected) != len(actual):
    sys.exit("Missing or extra axiom reports")
for name, (reported, axioms) in zip(expected, actual):
    if reported != name and not reported.endswith("." + name):
        sys.exit("Wrong theorem " + reported)
    if {a.strip() for a in axioms.split(",")} != {"propext","Classical.choice","Quot.sound"}:
        sys.exit("Check axioms for " + name)
PY
done
