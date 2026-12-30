"""Extract the published height estimate without redeclaring the walk."""
from pathlib import Path
from hashlib import sha256
import sys
source=Path(sys.argv[1] if len(sys.argv)>1 else 'Envelope.lean').read_text(encoding='utf-8')
assert sha256(source.encode()).hexdigest()=='0b5d81a99275acef7e103300347fa15f2784957104b1c4e5196a7ff367fc0688'
body=source[source.index('-- Credit: @kamn, selected H3 lemmas'):source.index('noncomputable section\nnamespace RotorEnergy')]
dest=Path('LandingGeometry.lean')
content='''import Mathlib
import WorkCheck

/-!
Height bound extracted from the verified envelope of Liuning Peng with
OpenAI Codex. Credits to @kamn and @joaotiagojose below. Apache-2.0.
The statement definitions are supplied by WorkCheck.
-/
'''+body.rstrip()+'\n\n#print axioms HalfPlane.growth\n'
if dest.exists() and dest.read_text()!=content: raise FileExistsError('Use a fresh work directory')
dest.write_text(content,encoding='utf-8')
print(sha256(content.encode()).hexdigest(),dest.name)
