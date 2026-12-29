"""Fetch hash-pinned public inputs and remove the upstream challenge placeholder."""
from pathlib import Path
from hashlib import sha256
from urllib.request import urlopen
import sys

commit = '2297210169477f398f5c13ab96d9801c164cf052'
slug = 'finance-berry-two-armed-bandit'
def source(p, digest):
    url = f'https://raw.githubusercontent.com/lefttosolve2/open-math-agents/{commit}/{p}.lean'
    with urlopen(url, timeout=60) as response:
        data = response.read()
    if sha256(data).hexdigest() != digest:
        raise ValueError('Unexpected upstream data in ' + p)
    return data.decode()

if len(sys.argv) != 2:
    raise SystemExit('Use python3 prepare.py NEW_DIRECTORY')
dst = Path(sys.argv[1])
dst.mkdir()
s = source('statements/' + slug, 'f9c83d617964940be1e7c79699baa28348f6e3317130786aac390ba0bf82a9fd')
r = source('reductions/' + slug + '.R3', '314ea61068925323a69408d4ea2aecc91c8ef8332b551e96bfede3c04a432e56')
target = s.split('theorem main : ')[1].split(' := by')[0]
s = s[:s.index('/-- With a higher')]+s[s.index('end OMA.'):]
r = r.replace('type_of% @OMA.S_finance_berry_two_armed_bandit.main', target)
files = [s, r] + [Path(__file__).with_name(name).read_text() for name in ['Reduction.lean','Guard.lean']]
s='''import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
'''
for data in files:
    s+='\n'.join(line for line in data.splitlines() if not line.startswith('import '))+'\n'
if sha256(s.encode()).hexdigest() != '2a6032705aa4e5b62a4b3e075172a53df92ae14508ae19cd3e2d4a2ffdc9ebb4':
    raise ValueError('Replay source mismatch')
(dst/'Slim.lean').write_text(s)
