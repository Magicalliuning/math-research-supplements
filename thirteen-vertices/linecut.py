"""Final edge transfer under the certified linear support; no native imports."""
from cut44 import *
import linear34 as linear

@cache
def broad(k,x):
    if linear.D%D:raise ValueError('grid')
    tilt_step=linear.D//D
    return max(ceildiv(V*C(k,x+j),linear.BASE+linear.RATE*(j-1)*tilt_step//linear.D)
               for j in range(1,RIGHT+1))

def compute(box,k,sigs):
    i=len(k)-2
    limit=initial(box,k,sigs,30)
    if k[i]>3 or box[i][0]*linear.D<linear.START*D:return limit
    w=graph(box,sigs)
    z=0;r=V
    for j in range(i):
        f=broad(k[j],min(FULL,w[i][j]))
        z=max(z,ceildiv(r*f,V))
        r=up(r,hi(box[j][0]))
    return min(limit,z)

class Linear(Cut):
    def __init__(self,box,k,sigs):
        Span.__init__(self,box,k,sigs)
        self.bound=compute(box,k,sigs)
if __name__=='__main__':invoke(Linear)
