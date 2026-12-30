"""Two edges up to P, then three edges to D. Intermediate slots are distinct."""
from replay_sext import *

class Mixed(LinkShape):
    def prepare(self,box,B,wings):
        need(wings==(1,-1),'R-T-P side branch')
        Limited.prepare(self,box,B,wings)
        LinkShape.prepare(self,box,B,wings)
    def bounded(self,i,t,v):
        if i==0:return Limited.bounded(self,i,t,v)
        # In the P group, the children of the first intermediate are
        # already contained in C2. The last intermediate uses its own ball.
        return LinkShape.bounded(self,i,t,v)

class TwoThree(Sext):
    shape_kind=Mixed
    def along_second(self,mask,t,n,cut,aux):
        # The V contact of I,U,V,J is valid upon padding R,R,T,P.
        need(self.steps==(2,3),'ordered lengths')
        super().along_second(mask,t,n,cut,aux)

def link23_rule(name):
    need(name=='link23','mixed link identity')
    plan=((bare(1),bare(2),bare(4)),(2,3),7,(1,-1),True)
    return (plan,None,None),TwoThree,()
if __name__=='__main__':
    for name in sys.argv[1:]:
        with open('proof/'+name+'.cert','rb') as stream:
            replay(name,stream,*link23_rule(name))
