"""Build a compact, independent replay of the mass theorem from source files."""
from pathlib import Path
from hashlib import sha256
import sys

if len(sys.argv) != 2:
    raise SystemExit('Use python3 compact-mass.py FRESH_PREPARED_FOLDER')
dst = Path(sys.argv[1])
root = Path(__file__).resolve().parent
mods = ['Regret','Perturb','SafetyMargin','Small','SmallAll','SmallGuard',
        'ConvexKernel','Anti','ConvexValue','Price','Cone','Half']
src = {}
for f in ['External','Reduction','Free','Runs','Solo','Allowance']:
    src[f] = (dst/(f+'.lean')).read_text()
for f in mods:
    src[f] = (root/(f+'.lean')).read_text()
def section(name):
    return '\n'.join(l for l in src[name].splitlines() if not l.startswith('import '))+'\n'
out = '''import OMAReductions.R_finance_berry_two_armed_bandit_R3
import Mathlib
'''
for f in ['External','Reduction','Free','Runs']:
    out += section(f)
# The definition and the three elementary run lemmas suffice. This avoids
# importing the earlier chain leading to the least-counterexample theorem.
a = src['Allowance']
out += '''namespace BerryAllowance
open BerryCrossing
noncomputable '''+a[a.index('abbrev run '):a.index('abbrev posGap')]+'''end BerryAllowance
namespace BerryRuns
open BerryCrossing
open BerryAllowance (run)
'''
s = src['Solo']
out += s[s.index('lemma run_nil'):s.index('/-- Even')]+s[s.index('lemma step_loss'):s.index('theorem trace')]+'end BerryRuns\n'
for f in mods:
    out += section(f)
assert not any(bad in out for bad in ('sorry','admit','native_decide','\naxiom '))
with (dst/'MassTheorem.lean').open('x') as f:
    f.write(out)
for path in ['OMAStatements/S_finance_berry_two_armed_bandit.lean',
             'OMAReductions/R_finance_berry_two_armed_bandit_R3.lean','MassTheorem.lean']:
    print(sha256((dst/path).read_bytes()).hexdigest(), path)
