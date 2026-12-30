from replay_shift import *
class ExtraRoot(Oblique):
    def project(self,t,e):
        return max(shifted(t),super().project(t,e))
class AtP(SplitCheck):
    def __init__(self,box,plan):
        H,self.steps,self.skip,self.wings,quarter=plan
        d=ExtraRoot(box[:3],H);d.zones=Z15
        Check.__init__(self,d,quarter)
def check72(tok):
    if tok=='f002_1':
        cfg=(((bare(0),bare(2),bare(4)),(2,3),6,(1,-1),True),None,holding(Z44));checker=SplitCheck
    elif tok=='tpd72':
        cfg=(((bare(1),shifted,bare(4)),(1,3),6,(-1,-1),True),None,holding(Z15));checker=SplitCheck
    elif tok=='pad72':
        cfg=(((shifted,bare(1),bare(4)),(1,2),6,(-1,-1),True),None,None);checker=AtP
    else:raise ValueError(tok)
    with open('proof/'+tok+'.cert','rb') as f:replay(tok,f,cfg,checker)
if __name__=='__main__':
    for tok in sys.argv[1:]:check72(tok)
