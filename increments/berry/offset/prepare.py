"""Rebuild the prior formalization and check the source digests."""
from pathlib import Path
from hashlib import sha256
import sys,subprocess
if len(sys.argv)!=2:raise SystemExit('python3 prepare.py NEW_DIRECTORY')
here=Path(__file__).resolve().parent
dest=Path(sys.argv[1])
subprocess.run([sys.executable,str(here.parent/'two_successes'/'prepare.py'),str(dest)],check=True,stdout=subprocess.DEVNULL)
inputs={'Kernel30':'cfef88d7043b19679edfb1013869ab7761d3356118cae93683e0897290b19a98',
        'AllGates':'9300b9cbac552b75d5c4bbbd46ec39c0adabf9641eb58d9ffa990c8f2e367aec',
        'FirstTools':'272431fe8190d86f8f53ef5e0ca4f29ffb8b437c8ad199518226bbde012b35c2'}
for mod,expected in inputs.items():
    name=mod+'.lean'
    if mod=='FirstTools':(dest/name).write_bytes((here/name).read_bytes())
    src=(dest/name).read_bytes()
    if any(t in src for t in (b'sorry',b'admit',b'native_decide',b'\naxiom ')):raise ValueError(name)
    if sha256(src).hexdigest()!=expected:raise ValueError(name)
    print(expected,name)
