"""Replay in a clean directory with Lean 4.33.1 and Mathlib on LEAN_PATH."""
import hashlib
import os
import re
from pathlib import Path
from subprocess import run
import tempfile
from urllib.request import urlopen

base = 'https://raw.githubusercontent.com/lefttosolve2/open-math-agents/8801a801e62d83169d87051b9b64e03da7dc8434/'
root = Path(__file__).resolve().parent
statement = 'statements/oeis-a266191.lean'
red = 'reductions/oeis-a266191.R2.lean'
r1 = 'reductions/oeis-a266191.R1.lean'
byte = 'reductions/oeis-a266191.R1.H1.R1.lean'
protocol = ('https://raw.githubusercontent.com/openai/math/0364b3e06d1c3b91010358658966a9ae79491f15/'
            'lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Protocol.lean')
cousin = 'https://raw.githubusercontent.com/lefttosolve2/open-math-agents/b931e791393309d2ffd1faa1f7d208fd85611c4a/'
cstat = cousin + 'statements/oeis-a269363.lean'
cred = cousin + 'reductions/oeis-a269363.R2.lean'
cproof = cousin + 'proofs/oeis-a269363.R2.H1.lean'
r2h3 = ('https://raw.githubusercontent.com/lefttosolve2/open-math-agents/'
        'f58c686a30b6a73065508bdcce9e1fb0c10bc501/reductions/oeis-a266191.R2.H3.R1.lean')
r1h1r1h1r1 = ('https://raw.githubusercontent.com/lefttosolve2/open-math-agents/'
              'dee1af6efaa2f0604521a78f327c2b98bc3ca38e/reductions/oeis-a266191.R1.H1.R1.H1.R1.lean')
r3 = ('https://raw.githubusercontent.com/lefttosolve2/open-math-agents/'
      'dee1af6efaa2f0604521a78f327c2b98bc3ca38e/reductions/oeis-a266191.R3.lean')
pins = {
    r2h3: '38492a1c70aa58521c86d88c8183b4fee7144d8e4dc16f6021c7f2c48d9db8f1',
    r1h1r1h1r1: '4944f93bfa152ecad67b6e7b69240031195e61517ee23343ddf826b2487b586d',
    r3: '708c3cac466dbe7e4c6ff5581bda2d2a32ce335e8ba71a424786c289f3478741',
    cstat: '810570d1edf9dcf05499c08a65bec269eddbb88db4cdff70073d0696bf5f97d4',
    cred: '3f9cf1fcbd3316b3925aa5567c9b8c7e0c0522b35b16df5a1845a5e574fcca20',
    cproof: '6a6e98c9541ff1cdc46fb9594d1dc5855a6866f32d9bf785399a8f3969529da3',
    protocol: 'a84117047b6af1a3c0bef4df274a1303fd57a01a06d97ae3766f0ffecead9fe0',
    r1: '5fe2cfc494730f14637d1549ebddf1f95c0a21c74a572c91092983ab40b3f631',
    byte: '20f2f08103ff9a0c16ba5e24443f2dafd56611245199dea724fad7259606a7d1',
    statement: '1962d8fdd0c922df4b669575868f6916e381dd8fd749fa9eebf784ce8655e6e2',
    red: '5a60382a715628211cfa6b692581129655e1f4c67e320d30906e6d0dca149db5',
}


def get(name):
    data = urlopen(name if name.startswith('https://') else base + name, timeout=60).read()
    if hashlib.sha256(data).hexdigest() != pins[name]:
        raise ValueError(name)
    return data.decode('utf-8')


def files():
    # Keep the definitions. Remove the conjecture declaration and use its
    # proposition literally in the imported reduction.
    src = get(statement)
    target = src.split('theorem main :', 1)[1].split(':= by', 1)[0]
    yield 'OMAStatements/S_oeis_a266191', src.split('/-- Conjecture:', 1)[0] + 'end OMA.S_oeis_a266191\n'
    yield 'OMAReductions/R_oeis_a266191_R2', get(red).replace('type_of% @OMA.S_oeis_a266191.main', ' '.join(target.split()))
    yield 'OMAReductions/R_oeis_a266191_R1', get(r1).replace('type_of% @OMA.S_oeis_a266191.main', ' '.join(target.split()))
    yield 'OMAReductions/R_oeis_a266191_R1_H1_R1', get(byte)
    for mod in ['Midpoint', 'Audit', 'Compare', 'CheckComparison',
                'Growth', 'Switch', 'Bridges', 'CheckSwitch', 'Ratios', 'Forbidden', 'CheckRatio',
                'Count', 'Supply', 'CheckCount', 'Tails', 'CheckTails',
                'Trace', 'Occupancy', 'OddSupply', 'Lengths', 'CheckTrace',
                'Reflect', 'Proxy', 'CheckReflect', 'Join', 'TestWindow', 'CheckJoin', 'Seam', 'CheckSeam',
                'Match', 'Half', 'CheckHalf', 'Suffix', 'Modulus', 'ResidueCount', 'CheckResidues']:
        yield mod, (root / (mod + '.lean')).read_text(encoding='utf-8')

    yield 'SparseLiteral', (root / 'Sparse.lean').read_text(encoding='utf-8').replace(
        'type_of% @OMA.S_oeis_a266191.main', ' '.join(target.split()))
    yield 'CheckSparse', (root / 'CheckSparse.lean').read_text(encoding='utf-8')

    # Protocol definitions by OpenAI (Apache 2.0). Replace the module header for Lean 4.33.1.
    body = get(protocol)
    yield 'Protocol266', 'import Mathlib\n' + body[body.index('noncomputable section'):].rstrip() + '\n\nend\n'
    for mod in ['State', 'PrefixCheck', 'Information', 'CheckState', 'Rank', 'Minimal', 'CheckRank',
                'Continued', 'NoFull', 'CheckContinued',
                'Repair', 'Wide', 'Compress', 'ProductSpace', 'CheckWide']:
        yield mod, (root / (mod + '.lean')).read_text(encoding='utf-8')

    st = get(cstat)
    prop = ' '.join(st.split('theorem main :', 1)[1].split(':= by', 1)[0].split())
    yield 'OMAStatements/S_oeis_a269363', st.split('theorem main :', 1)[0] + 'end OMA.S_oeis_a269363\n'
    yield 'OMAReductions/R_oeis_a269363_R2', get(cred).replace('type_of% @OMA.S_oeis_a269363.main', prop)
    yield 'GraphInput', get(cproof) + '''
-- Export the existing simultaneous repetition lemma for the A266191 application.
namespace FibbinaryScale
open OMA.S_oeis_a269363
theorem repeat_for_odd (t a b : ℕ) (ht : t%2=1)
    (ha : IsFibbinary a) (hb : IsFibbinary b) :
    ∃ w : ℕ, 0 < w ∧ IsFibbinary (a*(t*w)) ∧ IsFibbinary (b*(t*w)) :=
  multiple t a b ht ha hb
end FibbinaryScale
'''
    for mod in ['PairGraph', 'PairLift', 'CheckGraph', 'Door', 'Propagation', 'CheckDoor', 'OddSet', 'CheckOddSet',
                'SparseCounts', 'Dense', 'Relative', 'CheckDense', 'Underbid', 'CheckUnderbid',
                'Four', 'FourApps', 'CheckFour', 'Radius', 'CheckRadius',
                'OddBits', 'CheckOddBits', 'ClassRecurrence', 'CheckClass', 'ClassGrowth', 'CheckClassGrowth']:
        yield mod, (root / (mod + '.lean')).read_text(encoding='utf-8')
    yield 'OMAReductions/R_oeis_a266191_R1_H1_R1_H2_R1', (root / 'OneBit.lean').read_text(encoding='utf-8')
    yield 'CheckOneBit', (root / 'CheckOneBit.lean').read_text(encoding='utf-8')
    yield 'OMAReductions/R_oeis_a266191_R2_H3_R1', get(r2h3)
    yield 'OMAReductions/R_oeis_a266191_R2_H3_R1_H2_R1', (root / 'MidOneBit.lean').read_text(encoding='utf-8')
    yield 'CheckMidOneBit', (root / 'CheckMidOneBit.lean').read_text(encoding='utf-8')
    yield 'OMAReductions/R_oeis_a266191_R2_H3_R1_H1_R1', (root / 'MidLowOneBit.lean').read_text(encoding='utf-8')
    yield 'CheckMidLowOneBit', (root / 'CheckMidLowOneBit.lean').read_text(encoding='utf-8')
    yield 'OMAReductions/R_oeis_a266191_R1_H1_R1_H1_R1', get(r1h1r1h1r1)
    yield 'OMAReductions/R_oeis_a266191_R1_H1_R1_H1_R1_H2_R1', (root / 'ValTail.lean').read_text(encoding='utf-8')
    yield 'CheckValTail', (root / 'CheckValTail.lean').read_text(encoding='utf-8')
    yield 'OMAReductions/R_oeis_a266191_R3', get(r3).replace('type_of% @OMA.S_oeis_a266191.main', ' '.join(target.split()))
    yield 'OMAReductions/R_oeis_a266191_R3_H2_R1', (root / 'R3OneBit.lean').read_text(encoding='utf-8')
    yield 'CheckR3OneBit', (root / 'CheckR3OneBit.lean').read_text(encoding='utf-8')


def audit(body, log):
    expected = set(re.findall(r"^#print axioms (\S+)", body, re.M))
    reported = {name: set(filter(None, deps.split(', '))) for name, deps in
                re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)}
    for name in re.findall(r"'([^']+)' does not depend on any axioms", log):
        reported[name] = set()
    if expected - reported.keys():
        raise RuntimeError(f"Missing axiom reports: {expected - reported.keys()}")
    for name in expected:
        extra = reported[name] - {'propext', 'Classical.choice', 'Quot.sound'}
        if extra:
            raise RuntimeError(f"Unexpected axioms for {name}: {extra}")
    return expected


verified = set()
with tempfile.TemporaryDirectory() as folder:
    env = dict(os.environ, LEAN_PATH=folder + os.pathsep + os.environ['LEAN_PATH'], LEAN_NUM_THREADS='1')
    for name, body in files():
        path = Path(folder, name + '.lean')
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(body, encoding='utf-8')
        print(name, hashlib.sha256(body.encode()).hexdigest(), flush=True)
        result = run(['lean', '-j1', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false',
             '-DwarningAsError=true', '-R', folder, '-o', str(path.with_suffix('.olean')),
             str(path)], cwd=folder, env=env, capture_output=True, text=True)
        print(result.stdout, end='')
        print(result.stderr, end='')
        result.check_returncode()
        verified.update(audit(body, result.stdout + '\n' + result.stderr))
print(f"Checked {len(verified)} distinct axiom reports")
