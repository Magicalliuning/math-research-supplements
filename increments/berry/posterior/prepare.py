"""Download pinned sources into a fresh directory and assemble the verified dependencies."""
from pathlib import Path
from hashlib import sha256
from urllib.request import urlopen
import sys,time

base="https://raw.githubusercontent.com/lefttosolve2/open-math-agents/6e465b48d2cfc7ffe9b22b0a9505328df9a7a2c2/"
inputs={'statements/finance-berry-two-armed-bandit.lean': 'f9c83d617964940be1e7c79699baa28348f6e3317130786aac390ba0bf82a9fd',
        'reductions/finance-berry-two-armed-bandit.R3.lean': '314ea61068925323a69408d4ea2aecc91c8ef8332b551e96bfede3c04a432e56',
        'reductions/finance-berry-two-armed-bandit.R3.H2.R1.lean': '2f1d57e6420367429c1bb5ac74d1b6f7980af557cec32306bc5920bf88785883',
        'reductions/finance-berry-two-armed-bandit.R2.lean': 'cf5139451b36392f392784b05ec5280578bf36991bdc9f078151221ae24c4799',
        'reductions/finance-berry-two-armed-bandit.R2.H2.R1.lean': '7a0c6e832018f68e2ecef702f5bebd8888141b6e5a4d88eb04c9fb036444a78b',
        'proofs/finance-berry-two-armed-bandit.R3.H1.lean': '7ad4aa02cd3590d47106488f7ed7c9d8a947da3fb119fe55ecc9b82c84e1d0a7',
        'proofs/finance-berry-two-armed-bandit.R3.H2.R1.H1.lean': 'fe3a95f80d097af8cd34f102e65dd881c4499e19722a5d275560c0d212e64489'}
if len(sys.argv)!=2:
    raise SystemExit("python3 prepare.py NEW_DIRECTORY")
root=Path(sys.argv[1])
root.mkdir()
data=[]
for key, digest in inputs.items():
    for attempt in range(4):
        try:
            with urlopen(base+key, timeout=60) as f: raw=f.read()
            break
        except OSError:
            if attempt==3: raise
            time.sleep(2**attempt)
    if sha256(raw).hexdigest()!=digest: raise ValueError(key)
    data.append(raw.decode().replace('\r\n','\n'))
target=data[0].split('theorem main : ')[1].split(' := by')[0]
data[0]=data[0][:data[0].index('/-- With a higher')]+data[0][data[0].index('end OMA.'):]
for i in (1,3):
    data[i]=data[i].replace('type_of% @OMA.S_finance_berry_two_armed_bandit.main',target)
for i,decl in [(5,'r3_edge'),(6,'r3_low')]:
    data[i]=data[i].replace('theorem OMA.solution :','theorem OMA.'+decl+' :')
parts=['import Mathlib']+['\n'.join(l for l in s.splitlines() if not l.startswith('import ')) for s in data]
out='\n\n'.join(parts)+'\n'
if any(b in out for b in ('sorry','admit','native_decide','\naxiom ')): raise ValueError('Unexpected dependency')
if sha256(out.encode()).hexdigest()!='cfef88d7043b19679edfb1013869ab7761d3356118cae93683e0897290b19a98': raise ValueError('Assembly changed')
(root/'Kernel30.lean').write_text(out)
for name in ['Trial30.lean']:
    s=Path(__file__).with_name(name).read_text()
    if name=='Trial30.lean' and 'def Full : Prop := '+target not in s: raise ValueError('Target changed')
    (root/name).write_text(s)
for f in sorted(root.glob('*.lean')):print(sha256(f.read_bytes()).hexdigest(),f.name)
