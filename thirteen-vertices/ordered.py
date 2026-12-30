"""Combine rank13's three-slot LP bounds with dynamic radius limits."""
from backprop import *
from rank13 import rows,dual_step
from rank_table import parse
def family(table):
    class Ordered(Back):
        def __init__(self,box,k,turn):
            super().__init__(box,k,turn)
            self.triples=rows(self,table)
        def cap(self,a,b):
            if not super().cap(a,b):return False
            return all(dual_step(c,h,g,a,b) for c,h,g in self.triples)
    return Ordered
def read_table(token):
    z=parse(token)
    if not 4<=len(z)<=6 or max(q[0] for q in z)>4:raise ValueError('ranked profile')
    return z,tuple(q[0] for q in z)
def check_order(token,f):
    z,k=read_table(token)
    install_globe()
    run(k,f,False,family(z),start=initial(k))
if __name__=='__main__':
    op,token,path=sys.argv[1:]
    if op!='replay':raise ValueError('operation')
    with open(path,encoding='ascii',newline='') as f:check_order(token,f)
