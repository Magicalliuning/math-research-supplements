"""Two three-edge chains. Only the terminal part of the first chain branches."""
from replay_sext import *
class Unbranched(LinkShape):
    children=((0,0),(1,1))
class Clean(Sext):
    shape_kind=Unbranched
def clean_rule(name):
    need(name=='clean33','two triples')
    plan=((bare(0),bare(2),bare(4)),(3,3),3,(-1,-1),True)
    return (plan,None,None),Clean,()
if __name__=='__main__':
    for name in sys.argv[1:]:
        with open('proof/'+name+'.cert','rb') as f:
            replay(name,f,*clean_rule(name))
