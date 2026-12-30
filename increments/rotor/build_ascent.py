"""Build the two independent proof candidates for PR 408996.
Run in a fresh build directory after build_work.py and geometry.py.
Use the shortened LandingGeometry.lean, not the triangle-specific bundle.
"""
from pathlib import Path
from hashlib import sha256
import re
red='oeis-a402155.R1.H4.R1.H1.R1.H1.R1.H2.R2.H3.R1'
def ns(s):return 'OMA.R_'+re.sub('[^a-zA-Z0-9]','_',s)
def src(m):return Path(m+'.lean').read_text(encoding='utf-8')
def drop(s):return '\n'.join(l.rstrip() for l in s.splitlines() if not l.startswith(('import ','#print ','#check '))).strip()
def seg(m,i,j):
 return '\n'.join(src(m).splitlines()[i-1:j])+'\n'
def w(i,j):return seg('WorkCheck',i,j)
def span(m,a,b):
 x=src(m);return x[x.index(a):x.index(b,x.index(a))]
def till(m,a):
 x=src(m);return x[:x.index(a)]
def rest(m,a):
 x=src(m);return x[x.index(a):]
def join(parts):
 return '\n\n'.join([drop(s)for s in parts])+'\n'
def first():
 small=join(['noncomputable section\nnamespace RotorDual\nopen Finset',w(34,34),w(45,46),w(109,109),w(338,342),'end RotorDual\nend',
 w(785,1210),w(1222,1233),'end RotorCycles\nend',w(1420,1427),w(1435,1435),w(1441,1449),'end RotorCycles\nend',
 w(1527,1536),w(1592,1596),'end RotorCycles\nend',w(1646,1825),w(1974,1979),w(2082,2084),w(2091,2111),w(2202,2209),'end RotorDual\nend'])
 green=join([seg('GreenBase',18,22),seg('GreenBase',39,41),'end RotorLog\nend',seg('GreenInf',3,232),'end RotorLog\nend'])
 # The general proof uses all scales. Omit the pass to the logarithmic estimates where no later line needs them.
 parts=[small,green]+[src(m)for m in 'DipoleProfile DipoleField GreenDipole RotorIdentity Shell RowVariation Angular Extraction RationalMode Transfer RowMode RowsBound LandingGeometry ExplicitLog DeltaLog'.split()]
 parts += [till('TimeWindow','lemma block_aggregate')+'\nend RotorMode\nend']+[src(m)for m in 'Truncated WindowCone CauchyPatch Strip StripMean BandAverage'.split()]
 parts += [till('HighBand','theorem strip_time_bound')+'\nend RotorMode\nend',till('Horizon','lemma local_congr')+'\nend RotorMode\nend',till('OrbitLift','theorem bounded_average')+'\nend RotorAscent\nend']
 return join(parts)
def second():
 proof=join([w(21,748),w(785,1825),w(1974,2374),'end'])
 parts=[proof]+[src(m)for m in 'Matching Primitive Scalar Optimal GreenBase GreenBounds GreenGrad GreenInf LogBound'.split()]
 parts+=['noncomputable section\nnamespace RotorLog\nopen Finset Real OMA.S_oeis_a402155\n'+rest('LogBoundAll','theorem energyDeficit_two_sided'),
 'noncomputable section\nnamespace RotorLog\nopen Finset Real OMA.S_oeis_a402155\n'+seg('Capacity',224,252)+rest('Capacity','theorem cesaro_discrepancy_bounded'),
 'noncomputable section\nnamespace RotorAscent\nopen Finset OMA.S_oeis_a402155\n'+span('OrbitLift','def scoreR','def probeR')+span('OrbitLift','theorem bounded_average','def noStair')+'\nend RotorAscent\nend']
 return join(parts)
def txt(i):
 credits='''/-!
Credit: @Magicalliuning (Liuning Peng), OpenAI Codex (GPT-6).
Earlier Green and capacity modules developed with Antigravity (Gemini).
Source: https://oeis.org/A402155 and Alper Ferudun's notes, §§2.8, 3.5 and 3.7.
Credit to @kamn, PR 188176, for the departure, landing and stack lemmas.
Source: https://github.com/kamn/open-math-agents/blob/58691f0e066bffccc8d7a36db3dd319459a48da6/proofs/oeis-a402155.R1.H4.R1.H1.lean
'''
 if i==1:
  credits+='''Credit to @joaotiagojose for the span and height estimate in notes
3161931, 3161933, 3161936. Compare the adjacent-block argument of note 3161971.
The new time-local estimate uses the truncated quadratic moment, a signed
inverse-square angular term and cancellation by a discrete Cauchy primitive.
Source: https://github.com/Magicalliuning/math-research-supplements/blob/3a86726ce5c06a87dfef6c21ac30d9150e8ad880/increments/rotor/Horizon.md
'''
 else:
  credits+='''Uses Ho2ru's variational approach on the parent board, notes 2743439,
2743559 and 2744056. The complete Lean proof includes the rooted last-exit
comparison, the actual flow cost increments and the two-sided energy estimate.
Source: https://github.com/Magicalliuning/math-research-supplements/tree/01a5444a4d92cb8b8c17ce0fc693c5b29a0323de/increments/rotor
'''
 part=first()if i==1 else second()
 if i==1:part=part.replace('apply Complex.ext <;> simp [zeta] <;> ring','apply Complex.ext <;> simp [zeta]')
 end='  exact RotorAscent.bounded_average'
 if i==1:end='  simpa only ['+ns(red)+'.H1,\n    RotorAscent.scoreR,RotorAscent.probeR,RotorMode.horizon,RotorMode.arrow,\n    RotorMode.rationalCell,RotorOdometer.stopTime,zero_sub,zero_add] using! RotorAscent.finite_error'
 return 'import OMAReductions.'+ns(red)[4:]+'\nimport Mathlib\n\n'+credits+'-/\n\n'+part+'\ntheorem OMA.solution : '+ns(red)+'.H'+str(i)+' := by\n'+end+'\n'

if __name__=='__main__':
    expected=['62c31770337c8d18cd094635384b8b782a063dde84b4a51baf8ed9f631ad3094','edb5a9f2aa0703055898f62809cdadb2339bab689217e862ef051fb9f1378cda']
    for i in [1,2]:
        b=txt(i).encode('utf-8')
        if sha256(b).hexdigest()!=expected[i-1]: raise ValueError('Different input for H'+str(i))
        p=Path(red+'.H'+str(i)+'.lean')
        if p.exists() and p.read_bytes()!=b:raise FileExistsError(str(p))
        p.write_bytes(b)
        print(expected[i-1],p)
