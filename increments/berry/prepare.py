"""Fetch hash-pinned public inputs and remove the upstream challenge placeholder."""
from pathlib import Path
from hashlib import sha256
from urllib.request import urlopen
import sys
import time
from urllib.error import URLError

commit = '2297210169477f398f5c13ab96d9801c164cf052'
slug = 'finance-berry-two-armed-bandit'
def source(p, digest, url=None):
    url = url or f'https://raw.githubusercontent.com/lefttosolve2/open-math-agents/{commit}/{p}.lean'
    for i in range(4):
        try:
            with urlopen(url, timeout=60) as response:
                data = response.read()
            break
        except (URLError, TimeoutError):
            if i == 3:
                raise
            time.sleep(2**i)
    if sha256(data).hexdigest() != digest:
        raise ValueError('Unexpected upstream data in ' + p)
    return data.decode()

if len(sys.argv) != 2:
    raise SystemExit('Use python3 prepare.py NEW_DIRECTORY')
dst = Path(sys.argv[1])
dst.mkdir()
s = source('statements/' + slug, 'f9c83d617964940be1e7c79699baa28348f6e3317130786aac390ba0bf82a9fd')
r = source('reductions/' + slug + '.R3', '314ea61068925323a69408d4ea2aecc91c8ef8332b551e96bfede3c04a432e56')
h = source('proofs/' + slug + '.R3.H1', '7ad4aa02cd3590d47106488f7ed7c9d8a947da3fb119fe55ecc9b82c84e1d0a7')
external = source(
    'HighMean', '60a2ccc56d013f69a7704af400ca4e83ad0d25ccf5e111d77d5cc8f7437087c8',
    'https://raw.githubusercontent.com/TommyMaHaoKun/Quod-Erat-Demonstrandum-ex-Machina/'
    'bf5dc86a8bad289c1ca86c504cbbdbe95994c94b/indifference-test-for-berrys-bandit-conjecture/crossing/HighMean.lean')
external = external.replace('finance_berry_two_armed_bandit_R1_H1_R1', 'finance_berry_two_armed_bandit_R3')
external = external.replace('#print axioms BerryCrossing.high_mean', '')
proto = source(
    'Protocol', 'a84117047b6af1a3c0bef4df274a1303fd57a01a06d97ae3766f0ffecead9fe0',
    'https://raw.githubusercontent.com/openai/math/0364b3e06d1c3b91010358658966a9ae79491f15/'
    'lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Protocol.lean')
proto = "import Mathlib\n-- Definitions adapted from OpenAI's BSD/P2/Protocol.lean (Apache-2.0).\n-- Only the header and closing section differ from the pinned source.\n-- https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Protocol.lean\n" + proto[proto.index('noncomputable section'):].rstrip() + '\n\nend\n'
target = s.split('theorem main : ')[1].split(' := by')[0]
s = s[:s.index('/-- With a higher')]+s[s.index('end OMA.'):]
r = r.replace('type_of% @OMA.S_finance_berry_two_armed_bandit.main', target)
files = {'OMAStatements/S_finance_berry_two_armed_bandit.lean': s,
         'OMAReductions/R_finance_berry_two_armed_bandit_R3.lean': r,
         'Established.lean': h, 'External.lean': external, 'ChargeDefs.lean': proto}
for name in ['Reduction.lean','Guard.lean','Bridge.lean','Shift.lean','Reversal.lean','Transfer.lean','FailureTest.lean','Bound.lean','Barrier.lean','Offset.lean','Wide.lean','Witness.lean','Harmonic.lean','Seven.lean','Gain.lean','Slice.lean','Uniform.lean','Frontier.lean','Lattice.lean','Separation.lean','Mesh.lean','Narrow.lean','Allowance.lean','AllowanceTest.lean','Runs.lean','Solo.lean','Pivot.lean','Rival.lean','RivalCount.lean','QuadraticLow.lean','Free.lean','FloorLaw.lean','LinearBarrier.lean','LinearLow.lean','Recovery.lean','Returning.lean','Moments.lean','Probe.lean','Duel.lean','SinglePrior.lean','FailureTie.lean','Cell.lean','CheckCell.lean','Grid.lean','Discard.lean','Dense.lean','Arithmetic.lean']:
    files[name] = Path(__file__).with_name(name).read_text()
if '(' + target + ') ↔ H1 ∧ H2' not in files['Bridge.lean']:
    raise ValueError('Target mismatch')
for name, data in files.items():
    if any(bad in data for bad in ['sorry','admit','native_decide','\naxiom ']):
        raise ValueError(name)
    (dst/name).parent.mkdir(exist_ok=True)
    (dst/name).write_text(data)
    print(sha256(data.encode()).hexdigest(), name)
