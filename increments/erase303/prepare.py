"""Assemble Prior.lean from the pinned public statement, reduction, H1 and board."""
from pathlib import Path
from hashlib import sha256
from urllib.request import urlopen
import re, json, time
rev = '8801a801e62d83169d87051b9b64e03da7dc8434'
def get(name):
    path = Path('refs', name)
    if path.is_file():
        return path.read_text(encoding='utf-8')
    if name == 'board':
        url = 'https://lefttosolve.com/api/desk/board?problem=oeis-a303462&since=2662933'
    else:
        folder = 'proofs' if 'H1' in name else 'reductions' if 'R1' in name else 'statements'
        url = f'https://raw.githubusercontent.com/lefttosolve2/open-math-agents/{rev}/{folder}/{name}'
    for attempt in range(4):
        try:
            with urlopen(url, timeout=40) as reply:
                return reply.read().decode()
        except OSError:
            if attempt == 3:
                raise
            time.sleep(2)
t=get('oeis-a303462.lean').replace('theorem main : Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} := by\n  sorry','def Target : Prop := Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}')
r=get('oeis-a303462.R1.lean')
h=get('oeis-a303462.R1.H1.lean')
d={i['id']:i['note'] for i in json.loads(get('board'))['notes']}
def block(i,tag):
 s=d[i]; return s[s.index(tag):]
b='\n'.join([block(2662934,'import Prior'),block(2662943,'lemma fill_more'),block(2662947,'noncomputable def growAt'),block(2662958,'lemma earlier'),block(2662963,'import Choice'),block(2663208,'import Window'),block(2663211,'theorem product_iff').split('/- Paper')[0]])
def strip(s):return re.sub('^import .*$', '',s,flags=re.M).replace('type_of% @OMA.S_oeis_a303462.main','OMA.S_oeis_a303462.Target').replace('OMA.P_oeis_a303462_R1_H1.main','OMA.solution')
prior = (t+'\n'+strip(r)+'\n'+strip(h)+'\n-- Board code by @Ho2ru\n'+strip(b))
if sha256(prior.encode()).hexdigest() != 'f0bbe9ddde7c54df908d2d812a2376cdbc1fb0e37898bfed2b8345c7d85a8311':
    raise ValueError('The dependency sources do not match the checked version')
with Path('Prior.lean').open('x',encoding='utf-8') as out:
    out.write(prior)
