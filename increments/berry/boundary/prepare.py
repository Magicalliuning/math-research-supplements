"""Prepare a clean author replay from the pinned OMA input files."""
from pathlib import Path
from hashlib import sha256
import sys,subprocess
if len(sys.argv)!=2:raise SystemExit('python3 prepare.py NEW_DIRECTORY')
here=Path(__file__).resolve().parent
dst=Path(sys.argv[1])
subprocess.run([sys.executable,str(here.parent/'two_successes'/'prepare.py'),str(dst)],check=True)
inputs={'FirstTools.lean': ('offset', '272431fe8190d86f8f53ef5e0ca4f29ffb8b437c8ad199518226bbde012b35c2'),
        'OnePath.lean': ('fraction', 'a5a574ca36952219313ad9aa4eb2b5f6f93ec2efa639f358b5920a9fcf72ed15'),
        'AtLast.lean': ('boundary', '6eea3ddd601030307446135b1d094930700f57b2581b9f15fe743840539b9b8a'),
        'BoundaryMain.lean': ('boundary', 'cd77bc43b9c2f8c09818feb1bfcfa8e183cb49ef33e207ecc3d4745925144a9b'),
        'RowZero.lean': ('boundary', 'a515cfd30477f4aa73f24e3bf8bd1ce608894de344d07b7e91224089e604cd0a')}
for f,(scope,digest) in inputs.items():
    src=(here.parent/scope/f).read_bytes()
    if any(t in src for t in (b'sorry',b'admit',b'native_decide',b'\naxiom ')):raise ValueError(f)
    if sha256(src).hexdigest()!=digest:raise ValueError(f)
    (dst/f).write_bytes(src)
    print(digest,f)
