"""Assemble the preceding formal results, then the two independent modules."""
import subprocess,sys
from pathlib import Path
from hashlib import sha256
if len(sys.argv)!=2:raise SystemExit('python3 prepare.py NEW_DIRECTORY')
here=Path(__file__).resolve().parent
dst=Path(sys.argv[1])
subprocess.run([sys.executable,str(here.parent/'offset'/'prepare.py'),str(dst)],check=True)
for f in ('Fraction.lean','OnePath.lean'):
    src=(here/f).read_bytes()
    if any(t in src for t in (b'sorry',b'admit',b'native_decide',b'\naxiom ')):raise ValueError(f)
    (dst/f).write_bytes(src)
    print(sha256(src).hexdigest(),f)
