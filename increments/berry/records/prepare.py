"""Prepare a clean author replay from the pinned OMA input files."""
from pathlib import Path
from hashlib import sha256
import sys,subprocess
if len(sys.argv)!=2:raise SystemExit('python3 prepare.py NEW_DIRECTORY')
here=Path(__file__).resolve().parent
dst=Path(sys.argv[1])
subprocess.run([sys.executable,str(here.parent/'two_successes'/'prepare.py'),str(dst)],check=True)
inputs={'Price.lean': ('price', '78f71e55bea37eae401930d760398f96b4a00e1a333e2c8dad160b5d5570a082'),
        'Records.lean': ('records', 'a4df8b4109ef54872ab02059b11fa49acd095930a43b2b68b3d661cc4a116510'),
        'RecordsPrice.lean': ('records', '1b89bd3953273cb1a046b614e39860176844bb2bd379da9eeb12a6f6df837478')}
for f,(scope,digest) in inputs.items():
    src=(here.parent/scope/f).read_bytes()
    if any(t in src for t in (b'sorry',b'admit',b'native_decide',b'\naxiom ')):raise ValueError(f)
    if sha256(src).hexdigest()!=digest:raise ValueError(f)
    (dst/f).write_bytes(src)
    print(digest,f)
