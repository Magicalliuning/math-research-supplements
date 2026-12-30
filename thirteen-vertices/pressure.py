"""Transmit centroid support deficits to all suffixes, not just the axis edge."""
from span import *

def suffix_row(c,cs):
    g=list(c)
    for j in range(len(c)-2,0,-1):
        g[j]=max(g[j],up(g[j+1],cs[j]))
    return tuple(g)

class Pressure(Span):
    def __init__(self,box,k,sigs):
        super().__init__(box,k,sigs)
        self.pairs=[(c,h,suffix_row(c,self.cs)) for i,c,h,g,pairs in self.nodes]
    def cap(self,a,b):
        if not super().cap(a,b):return False
        for c,h,g in self.pairs:
            p=max(x*y for x,y in zip(a,h))
            for i in range(1,self.m+1):
                if 3*b[i-1]*c[i-1]>=p:break
                if 3*b[i]*g[i]<p:return False
                a[i]=max(a[i],p//(3*g[i]))
        return True

if __name__=='__main__':invoke(Pressure)
