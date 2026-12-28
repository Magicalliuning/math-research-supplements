"""Try a subset of the rigorous sweeps before the full integer check."""
from replay_wide import *
def faster(Full,mode='quarter'):
 class Light(Full):
    def sweep(self):
        if self.skip==10:
            self.tighten(2,1,3*cap(4,self.shape.U[2]))
        B=self.B
        if self.quarter:
            m,n=self.shape.outside()
            for i in range(3):self.tighten(i,2,max(link(B[i][0],m),link(B[i][1],n)))
        if mode=='quarter':return
        sh=self.shape
        axes=[(0,1,0),(0,1,sh.L[0]),(1,2,sh.L[2]),(0,2,sh.L[1]//2)]
        if mode=='weak':axes=axes[:1]
        for i,j,t in axes:
            if t>=R:continue
            c,p=sh.col(i,j,t)
            for k in range(3):
                if p[k]<=3*c[k]:continue
                x=(k+1)%3;y=(k+2)%3
                for a,b in enumerate(B):
                    if b[x]>=INF or b[y]>=INF:continue
                    self.tighten(a,k,up(3*max(b[x]*c[x],b[y]*c[y]),p[k]))
 class Reader:
    counts=Counter()
    def __init__(self,box,plan):
        self.plan=plan
    def leaf(self,box,steps,skip,w):
        try:Light(box,self.plan).leaf(box,steps,skip,w)
        except ValueError:
            self.counts['normal']+=1
            Full(box,self.plan).leaf(box,steps,skip,w)
        else:self.counts['short']+=1
 return Reader


def read(name,cfg,full,extra=()):
    cls=faster(full)
    with open('proof/'+name+'.cert','rb') as stream:replay(name,stream,cfg,cls,extra)
    print('PASS sweep modes',name,dict(cls.counts),flush=True)
def check(name):
    if name=='coop424':
        from replay_vee import Vcheck
        plan=((bare(3),bare(2),bare(4)),(1,2),10,(-1,2),True)
        return read(name,(plan,None,None),Vcheck)
    if name=='dvb':
        from replay_dvb import dvb_rule
        return read(name,*dvb_rule(name))
    if name=='link23':
        from replay_link23 import link23_rule
        return read(name,*link23_rule(name))
    if name=='clean33s':
        from replay_clean33 import clean_rule
        return read(name,*clean_rule(name))
    raise ValueError('unbound model')
if __name__=='__main__':
    for name in sys.argv[1:]:check(name)
