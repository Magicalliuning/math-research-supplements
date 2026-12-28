"""Optional acceleration of the integer rows before the unchanged product check.
No geometric bound is read from disk. Checks can entirely omit this module.
"""
from array import array
from itertools import chain
from pathlib import Path
import ctypes,sys
import replay_balance as original
from replay_balance import Q,N,hi,cap,tri_lower,need
class Rows:
    def __init__(self,path):
        need(array('q').itemsize==8 and Q==10**7 and N==2880 and original.SCALE==10**8 and original.BASE==10**9,'integer format')
        self.lib=ctypes.CDLL(path)
        v=ctypes.c_void_p
        self.lib.span_bounds.argtypes=(v,v,v,v,ctypes.c_longlong,v)
        self.lib.span_bounds.restype=None
        self.lib.evaluate.argtypes=(v,)*8
        self.lib.evaluate.restype=None
        self.m=0;self.n=0;self.count=0
        self.table=array('q',chain((hi(i) for i in range(N+1)),(cap(k,i) for k in (1,2) for i in range(N+1))))
    def sector(self,box,vals,slopes,dot,square,rows):
        a,b,lam,_=box
        par=array('q')
        for x in vals:
            if not Q//5<=x<4*Q:continue
            l=min((4*Q-x)*lam*tri_lower(y)//Q**2-hi(y) for y in (a,b))
            B=x*l//(2*Q)
            if B>=0:
                G=Q-B*B//x
                need(G>=0,'dual slack')
                par.extend((x,B,G))
        need(len(slopes)==len(dot)==len(square)==81,'slope mesh')
        x=[array('q',a) for a in [square,dot,slopes]]+[par]
        out=array('q',[0])*405
        self.lib.span_bounds(*(v.buffer_info()[0] for v in x),len(par)//3,out.buffer_info()[0])
        for i in range(5):rows[i]=out[81*i:81*(i+1)].tolist()
        self.m+=1
    def terminal(self,unit,depths,r,d0,ticks,tab,marks):
        need(2<=len(ticks)<=18 and len(depths)==unit.k+1 and 0<len(tab)<=96,'terminal data')
        m=len(marks[0]);n=len(marks)-1
        need(m and all(len(row)==m for row in marks) and len(unit.params)==len(unit.parts)==n+1,'contact table')
        header=(unit.k,unit.extra,r,d0,unit.axis,unit.core,len(ticks)-1,len(tab),m,n,len(unit.weights))
        lines=(a for d,b,p,c,z,f,y in tab for a in (d,b,p,c,abs(z-unit.t),f,y))
        segments=chain.from_iterable(chain.from_iterable(marks))
        intervals=chain.from_iterable(t+u for t,u in zip(unit.parts,unit.params,strict=True))
        data=[self.table]+[array('q',p) for p in (header,ticks,depths,lines,segments,intervals)]
        need(len(data[4])==7*len(tab) and len(data[5])==3*m*(n+1) and len(data[6])==7*(n+1),'data strides')
        k=5+3*len(unit.weights);out=array('q',[0])*((len(ticks)-1)*k)
        self.lib.evaluate(*(v.buffer_info()[0] for v in data+[out]))
        self.n+=1;self.count+=len(ticks)-1
        return [tuple(out[i:i+k]) for i in range(0,len(out),k)]
    def counts(self):return self.m,self.n,self.count
def attach(path):
    r=Rows(path)
    original._extra_math=r
    return r
if __name__=='__main__':
    engine=attach(sys.argv[1])
    for p in sys.argv[2:]:original.replay(Path(p))
    print('PASS integer spans',*engine.counts(),flush=True)

