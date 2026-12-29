"""Assemble a single Lean replay with hash-pinned public dependencies."""
import sys
from pathlib import Path
from urllib.request import urlopen
from hashlib import sha256

root = Path(__file__).resolve().parent
main = 'https://raw.githubusercontent.com/lefttosolve2/open-math-agents/2297210169477f398f5c13ab96d9801c164cf052/'
kamn = 'https://raw.githubusercontent.com/kamn/open-math-agents/58691f0e066bffccc8d7a36db3dd319459a48da6/'
inputs = [
    ('kamn1.lean', kamn+'proofs/oeis-a402155.R1.H4.R1.H1.lean',
     '9506e82e9898cb4ff275cc215fba1d2cf92fcc7346e585da7307cade1e15eb6c'),
    ('oeis-a402155.R1.H4.R1.H1.R1.H1.R1.lean', main+'reductions/oeis-a402155.R1.H4.R1.H1.R1.H1.R1.lean',
     '65333e1c1a5d3b80621c541158768fe6d21308258545247d8654cf46ba657862'),
    ('oeis-a402155.lean', main+'statements/oeis-a402155.lean',
     '0df4a0c714f9e1c0bf98770bdd70b7b2e55f3104ae8e89a3bcb8bfe5679a9cbd'),
]

def source(name, url, digest):
    if len(sys.argv) == 2:
        raw = (Path(sys.argv[1])/name).read_bytes()
    else:
        with urlopen(url,timeout=45) as r:
            raw = r.read()
    if sha256(raw).hexdigest() != digest:
        raise ValueError('hash mismatch: '+name)
    return raw.decode('utf-8')

def local(name):
    return (root/(name+'.lean')).read_text(encoding='utf-8')

def clean(code):
    return '\n'.join(line.rstrip() for line in code.splitlines()
                     if not line.startswith(('import ', '#print ', '#check '))).strip()

prior, reduction, original = (source(*p) for p in inputs)
prop = original.split('theorem main :')[1].split(' := by')[0].strip()
# Keep only the proposition under a fresh name. No original target theorem is imported.
prop = 'namespace OMA.S_oeis_a402155\n\ndef Four : Prop :=\n    '+prop+'\n\nend OMA.S_oeis_a402155'
dyadic = ('-- Credit: @Zihanbubu, merged dyadic argument.\n'
           'namespace OMA.R_oeis_a402155_R1_H4_R1_H1_R1_H1_R1\n'
           'open OMA.S_oeis_a402155\n'+reduction[reduction.index('theorem main :'):])
# Omit the endpoint of the older PR, whose H1 has different semantics from current main.
prior = ('-- Credit: @kamn, PR 188176.\n'+
         prior[prior.index('-- Departures'):prior.index('theorem OMA.solution :')])
prior = prior.replace('(type_of% @OMA.S_oeis_a402155.main)', 'OMA.S_oeis_a402155.Four')
prior = prior.replace('simp [step,Prod.ext_iff] <;> split_ifs', 'simp [step,Prod.ext_iff]; split_ifs')
res = local('Residue')
res = res[res.index('noncomputable section\nnamespace RotorCycles'):]
body = '\n\n'.join(['import Mathlib', clean(local('Envelope')), clean(dyadic), prop,
                     clean(prior), clean(res), clean(local('Witness')),
                     (root/'Equivalence.lean.in').read_text(encoding='utf-8').strip()])+'\n'
output = Path('Full.lean')
if output.exists() and output.read_bytes()!=body.encode():
    raise FileExistsError('Use an empty working directory to generate Full.lean')
output.write_bytes(body.encode())
print(sha256(body.encode()).hexdigest(),output)
