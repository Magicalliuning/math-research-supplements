from ordered import *
from last import limits
RANKTOKEN='210-321-000-432'
T,K=read_table(RANKTOKEN)
def outside(box,turn,spec):
    left,right,low,high=spec
    p,q=box[0]
    l,u=span_angle(box[1],box[2],turns(turn)[1])
    return u<=RIGHT and (p>right or q<left or u<low or l>high)
def restricted(spec):
    class Inside(family(T)):
        def __init__(self,box,k,s):
            self.skip=outside(box,s,spec)
            super().__init__(box,k,s)
        def cap(self,a,b):
            if self.skip:return False
            return super().cap(a,b)
    return Inside
def read_inside(token,f):
    install_globe()
    run(K,f,False,restricted(limits(token)),start=initial(K))
if __name__=='__main__':
    op,t,path=sys.argv[1:]
    if op!='replay':raise ValueError('operation')
    with open(path,encoding='ascii',newline='') as f:read_inside(t,f)
