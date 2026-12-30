"""Assemble the target from the pinned definitions in the adjacent directory."""
from pathlib import Path
from hashlib import sha256
import sys,subprocess
if len(sys.argv)!=2: raise SystemExit('python3 prepare.py NEW_DIRECTORY')
d=Path(sys.argv[1])
root=Path(__file__).resolve().parent
subprocess.run([sys.executable,str(root.parent/'posterior'/'prepare.py'),str(d)],check=True,stdout=subprocess.DEVNULL)
for f in ['AllGates.lean']:
    b=(root/f).read_bytes()
    if any(tag in b for tag in (b'sorry',b'admit',b'native_decide',b'\naxiom ')): raise ValueError(f)
    (d/f).write_bytes(b)
for f in ['Kernel30.lean','AllGates.lean']:
    print(sha256((d/f).read_bytes()).hexdigest(),f)
