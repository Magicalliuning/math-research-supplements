"""Assemble the isolated Lean tree, checking every generated input against its published hash."""
import hashlib
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
OUT = Path(sys.argv[1]).resolve()
OUT.mkdir(exist_ok=False)

def renamed(src):
    text = src.read_text(encoding='utf8')
    text = text.replace('Clone2.SOS.Fast', 'Clone2.SOS.Sparse')
    text = text.replace('sos.FastBridge', 'sos_l2.Sparse')
    if src.name == 'FastBridge.lean':
        lines = text.splitlines()
        assert lines[5].startswith('Provides a ')
        lines[5] = 'Provides a sparse pure-kernel (`decide +kernel`)'
        text = '\n'.join(lines)
    return ('\n'.join(line.rstrip() for line in text.rstrip().splitlines())+'\n').encode()

for line in (HERE/'inputs.sha256').read_text().splitlines():
    digest, name = line.split()
    dst = OUT / name
    dst.parent.mkdir(exist_ok=True)
    if name == 'sos_l2/replay.sh':
        data = (HERE/'level.sh').read_bytes()
    elif name == 'sos_l2/Sparse.lean':
        data = renamed(ROOT/'level2/sos/FastBridge.lean')
    elif name.startswith('sos_l2/'):
        replacement = HERE/'chunks'/dst.name
        data = replacement.read_bytes() if replacement.exists() else renamed(ROOT/'level2'/name)
    else:
        data = (ROOT/name).read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError('Unmatched file '+name)
    dst.write_bytes(data)

for part in ('word_bound','weighted'):
    (OUT/part).mkdir()
    for src in sorted((ROOT/part).glob('*.lean')):
        (OUT/part/src.name).write_bytes(renamed(src) if part=='weighted' else src.read_bytes())
