"""Recheck the 32 actual directions used by the earlier height-four theorem."""
from fractions import Fraction as F
from pathlib import Path
from prior.height4 import replay,direction,CELLS
def cord(w):
    raw=Path('data/height4.tsv').read_bytes()
    value=replay(raw)
    ratios=[]
    for j,row in enumerate(raw.splitlines()[:-1]):
        i,k,h,p=row.split()
        if int(i)!=j:raise ValueError('ray numbering')
        c,d=direction(F(int(k),100))
        if d<=0 or c<=0:raise ValueError('ray signs')
        if w*d>1+c:raise ValueError(('ancestor outside support',j,k,w,c,d,(1+c)/d))
        ratios.append((1+c)/d)
    if len(ratios)!=CELLS:raise ValueError('ray count')
    print('PASS height four',value,'checked rays',len(ratios),'transverse',w,'available',min(ratios),flush=True)
if __name__=='__main__':cord(F(11,10))
