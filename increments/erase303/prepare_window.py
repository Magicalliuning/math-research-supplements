"""Extract only the general Finset lemmas from Liuning Peng's A301743 file."""
from urllib.request import urlopen
from pathlib import Path
import hashlib
from time import sleep
rev='6b10770793119f82409b88dcd109af561cb66c5a'
url='https://raw.githubusercontent.com/Magicalliuning/math-research-supplements/'+rev+'/increments/sum301/Window.lean'
source=Path('refs/SumWindow.lean')
if source.is_file():
    raw=source.read_bytes()
else:
    for attempt in range(4):
        try:
            with urlopen(url,timeout=30) as reply:
                raw=reply.read()
            break
        except OSError:
            if attempt==3:raise
            sleep(2)
if hashlib.sha256(raw).hexdigest()!='760a7f073c900702ce5e9df49b253a7f4e40cf93239e77a8724e98b9834a433e':
    raise ValueError('Unexpected source revision')
text=raw.decode()
core=text[text.index('/-- A failed k-digit'):text.index('/-- Arbitrarily late windows')]
out='''import High
-- Liuning Peng (@Magicalliuning), with OpenAI Codex. General counting lemmas.
-- Source: '''+url+'''
-- The import and namespace are adapted. No sequence-specific theorem is copied.
namespace BlockTransfer
open scoped Classical
'''+core+'end BlockTransfer\n#print axioms BlockTransfer.leading_block\n'
with open('WindowHelper.lean','x',encoding='utf-8') as f: f.write(out)
