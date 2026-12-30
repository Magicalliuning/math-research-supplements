"""Exact sharpening of the admissible shape of a 4,3,4 two-edge configuration."""
from span import *
class Skip(Span):
    def cap(self,a,b):
        if len(self.K)!=3 or self.K[-1]!=4 or not 0<=self.K[0]<=4 or not 0<=self.K[1]<=3:
            raise ValueError('skip requires a 434 upper profile')
        l,h=span_angle(self.box[0],self.box[1],self.sigs[0])
        if h<=6*D or self.sigs[0][1]<=0:return False
        a[2]=max(a[2],max(0,lo(h)))
        c=C(4,h)
        a[2]=max(a[2],V*V//(3*c))
        return super().cap(a,b)
if __name__=='__main__':invoke(Skip)
