"""Additional fixed signed inclinations with exactly the REVERSE rule."""
from reverse_cut import *
import reverse as rev
ANGLES=(4,8,1,12,-3,16,-9,24)
FALLBACK=tuple(range(-26,33))
class ExtraArc(ReturnCut):
    def __init__(self,box,k,s):
        super().__init__(box,k,s)
        self.extra=len(self.axes)
        if self.extra!=42:raise ValueError('signature')
        self.axes.extend((1,None,None,None,'add') for z in ANGLES+FALLBACK)
    def test(self,j,a,b,how,parts=1,steps=12):
        if j<self.extra:return super().test(j,a,b,how)
        if how!='core':return False
        t=j-self.extra
        if t<len(ANGLES):return self.backward(1,ANGLES[t]*D,a,b)
        old=rev.BENDS
        try:
            rev.BENDS=tuple(range(2,90,2))
            return self.backward(1,FALLBACK[t-len(ANGLES)]*D,a,b)
        finally:rev.BENDS=old

def read_more(f):
    install_lens()
    run(BR,f,False,ExtraArc,start=start_bridge(BR))
if __name__=='__main__':
    op,name=sys.argv[1:]
    if op!='replay':raise ValueError('operation')
    with open(name,encoding='ascii',newline='') as f:read_more(f)
