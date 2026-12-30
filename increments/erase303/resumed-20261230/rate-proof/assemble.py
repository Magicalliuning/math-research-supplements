"""Assemble the local parent and the cone statement in the common A303462 model."""
from pathlib import Path
from hashlib import sha256
import re
def pinned(path,h):
    b=Path(path).read_bytes()
    if sha256(b).hexdigest()!=h:
        raise ValueError('Unexpected revision of '+path)
    return re.sub('^import .*?$','',b.decode(),flags=re.M).strip()
def combine(name,sources):
    with open(name+'.lean','x',encoding='utf-8') as out:
        out.write('import HalfCutWindow\n\n'+'\n\n'.join(pinned(p,h) for p,h in sources)+'\n')
combine('LocalParent',[
 ('OMAReductions/R_oeis_a303462_R1_H2_R2.lean','23703e42ace473f916d1d2cac92d8373e9706095a40133aeb05b93dd97ba4799'),
 ('OMAReductions/R_oeis_a303462_R1_H2_R2_H2_R1.lean','d36082acaad80324ec58ec3a74c6b356c5141ef08bd46a776c402ea14d24a2a9'),
 ('SuffixRate.lean','c2fea1141021755ca1aa505d057f4dda75ae847632fc8428c4b84a8bfcab216a')])
combine('ConeParent',[('oeis-a303462.R1.H2.R8.lean','8a60e2031af4091bda0de80686438294a04a1d5d41f528fa04849ad799fba58f')])
