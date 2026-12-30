"""A support bound on the children of the penultimate point of a three-step path."""
from replay_shift import *
class Penultimate(Limited):
    def prepare(self,box,B,wings):
        super().prepare(box,B,wings)
        self.q=max(box[4][0],0 if B[2][1]>=INF else Q**2//B[2][1])
    def bounded(self,i,t,v):
        if i!=1:return super().bounded(i,t,v)
        g=self.q
        z=cap(3,t);base=cap(2,t)
        if not g or z<=base:return z
        c=lo(t);d=lo(v);e=hi(self.L[2])
        def upper(x,y):
            need(x>=0 and y>=0,'dual signs')
            dist=Q**2+x**2+y**2+2*up(x*y*e,Q)-2*x*c-2*y*d
            r=ru(max(0,dist))+Q+x
            bound=r-2*x if r>=4*x else up(r*r,8*x)
            return up(bound-g*y//Q,2)
        m=Q**2-e*e
        def dual(u,w):
            if m<=100*Q:return max(u,0)
            return max(0,min(2*Q,(u*Q-w*e)*Q//m))
        z=min(z,upper(dual(c,d),dual(d,c)))
        if z<=base:return base
        z=min(z,upper(Q,0),upper(Q,max(0,d-e)))
        return max(base,min(z,cap(1,min(N,v+inv(g,True)))))
class PenCheck(SplitCheck):
    def __init__(self,box,plan):
        H,self.steps,self.skip,self.wings,quarter=plan
        Check.__init__(self,Penultimate(box[:3],H),quarter)
def verify(tok):
    if tok=='child1':
        cfg=(((bare(1),bare(2),bare(4)),(1,3),6,(-1,-1),True),None,holding(Z15))
    elif tok=='child2':
        cfg=(((bare(0),bare(2),bare(4)),(2,3),6,(0,-1),True),None,holding(Z44))
    else:raise ValueError(tok)
    with open('proof/'+tok+'.cert','rb') as f:replay(tok,f,cfg,PenCheck)
if __name__=='__main__':
    for tok in sys.argv[1:]:verify(tok)
