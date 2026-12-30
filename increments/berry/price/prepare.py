"""Prepare a clean author replay from the pinned OMA input files."""
from pathlib import Path
from hashlib import sha256
import sys,subprocess
if len(sys.argv)!=2:raise SystemExit('python3 prepare.py NEW_DIRECTORY')
here=Path(__file__).resolve().parent
dst=Path(sys.argv[1])
subprocess.run([sys.executable,str(here.parent/'two_successes'/'prepare.py'),str(dst)],check=True)
inputs={'Price.lean': ('price', '78f71e55bea37eae401930d760398f96b4a00e1a333e2c8dad160b5d5570a082'),
        'MassGap.lean': ('price', '0ef0949045b823e767724c18faa2c78a816376de3cef29a3d054878604ed410d'),
        'FreshPrice.lean': ('price', '7ba6e751e63d6f68404693f457aa709c75a4f085af3622cf59227375455f4a56')}
for f,(scope,digest) in inputs.items():
    src=(here.parent/scope/f).read_bytes()
    if any(t in src for t in (b'sorry',b'admit',b'native_decide',b'\naxiom ')):raise ValueError(f)
    if sha256(src).hexdigest()!=digest:raise ValueError(f)
    (dst/f).write_bytes(src)
    print(digest,f)
