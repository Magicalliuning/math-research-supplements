#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
py=${PYTHON:-python3}
run(){ "$py" -I -B -c 'import sys,runpy,os
file=sys.argv.pop(1)
sys.path.insert(0,os.path.dirname(os.path.abspath(file)))
sys.argv[0]=file
runpy.run_path(file,run_name="__main__")' "$@"; }
# Only Python standard library and the included read-only checkers.
run src/replay_map.py
run src/prior/quarter.py replay data/quarter.tsv
run src/prior/height4.py replay data/height4.tsv
run src/prior/pair44.py replay small data/p44s.txt
run src/prior/pair44.py replay large data/p44l.txt
run src/replay_parent.py
run src/replay_tri.py c022 early{0..7} late{0..7}
run src/replay_wide.py w0240 front2_{0..7} wing{0..7} t2_{0..7}
run src/replay_mixed.py mix15
run src/replay_child.py child1 child2
run src/replay_shift.py m002
run src/replay_broom.py k88_{0..7}
run src/replay_cylinder.py 1 2
run src/replay_fan.py full222
run src/replay_radius7.py
run src/check_radius7.py
run src/check_yaw.py
run src/replay_region.py
run src/check_bands.py
run src/check_tail2.py
run src/replay_beam_area.py
run src/check_balance.py phase1
run src/replay_balance.py proof/balance_phase1.json
run src/check_balance.py phaseBc
run src/replay_balance.py proof/balance_phaseBc.json
run src/check_geo56.py geoA
run src/replay_geo56.py proof/geoA.json
run src/replay_banks.py proof/coverB.json
run src/check_banks.py
run src/replay_tpd.py pad72 tpd72 f002_1
run src/replay_duo.py
run src/replay_cross.py
run src/replay_pairs.py pair22
run src/replay_over.py 01234567
run src/replay_high.py
run src/replay_cord.py
run src/replay_link23r.py
run src/prior5/raised.py
run src/replay_mast.py
run src/replay_154.py
run src/check_outward.py
run src/replay_cuts.py Pd
run src/replay_dependencies.py Pd
run src/negative_tests.py Pd
echo PASS all verifications
