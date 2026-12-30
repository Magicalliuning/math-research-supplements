"""Prepare the R1 scale comparison and verify all upstream file digests."""
from pathlib import Path
from hashlib import sha256
from urllib.request import urlopen
import sys

if len(sys.argv) != 2:
    raise SystemExit('python3 prepare.py NEW_DIRECTORY')
root = Path(__file__).resolve().parent
dst = Path(sys.argv[1])
dst.mkdir()
repo = 'https://raw.githubusercontent.com/lefttosolve2/open-math-agents/'
rev = 'd86f59107803e37fd8d957c08a8d37e7ea4b3dbb'
slug = 'finance-berry-two-armed-bandit'
def load(folder, suffix, digest):
    url = repo + rev + '/' + folder + '/' + slug + suffix + '.lean'
    with urlopen(url, timeout=60) as r:
        data = r.read()
    if sha256(data).hexdigest() != digest:
        raise ValueError('Changed source in ' + url)
    return data.decode()
s = load('statements', '', 'f9c83d617964940be1e7c79699baa28348f6e3317130786aac390ba0bf82a9fd')
r = load('reductions', '.R1', 'b498fc6205c92cc7a2170de31d0cfc579bd97de0add66626aed02e913cc8dddc')
m = load('proofs', '.R1.H2', '91607d4f4622e2f7db559cc7b8b63bdbcbea4304adef52a7a8fa041eb84e0206')
target = s.split('theorem main : ')[1].split(' := by')[0]
s = s[:s.index('/-- With a higher')]+s[s.index('end OMA.'):]
r = r.replace('type_of% @OMA.S_finance_berry_two_armed_bandit.main', target)
m = m.replace('theorem OMA.solution :', 'theorem OMA.ray_monotone :')
files = {'OMAStatements/S_finance_berry_two_armed_bandit.lean': s,
         'OMAReductions/R_finance_berry_two_armed_bandit_R1.lean': r,
         'OMAReductions/R_finance_berry_two_armed_bandit_R1_H1_R2.lean': (root/'RayReduction.lean').read_text(),
         'RayMonotone.lean': m, 'RayProof.lean': (root/'RayProof.lean').read_text(),
         'RayGuard.lean': (root/'RayGuard.lean').read_text()}
if '('+target+') ↔ H2' not in files['RayGuard.lean']:
    raise ValueError('Changed target')
for name, data in files.items():
    if any(bad in data for bad in ['sorry','admit','native_decide','\naxiom ']):
        raise ValueError(name)
    (dst/name).parent.mkdir(exist_ok=True)
    (dst/name).write_text(data)
    print(sha256(data.encode()).hexdigest(),name)
