"""Absorption of a single chain above a junction with a four-plus-four split."""
from replay_fan import *
from replay_parent import trig
def cylinder(m):
    need(m in (1,2),'prefix length')
    need(100*trig(N-R,5*N,5)[0]>77*Q,'transverse support at a right angle')
    plan=((bare(0),bare(0),bare(5)),(m,2),m+5,(m-2,0),False)
    def keep(box,op,v):
        if op!='K':return box
        need(not v,'retention syntax')
        w=FanCheck(box,plan)
        w.begin(box,plan[1],plan[2]);w.sweep()
        p=w.B[2][0];q=w.B[2][1]
        h=w.shape.U[1];b=w.shape.U[2]
        need(p<INF and q<INF and max(h,b)<=60*D,'projection geometry')
        need(100*max(p*hi(R-h),q*hi(R-b))<=77*Q**2,'root or middle projection')
        # The last intermediate is within b by the non-blocking condition.
        if m==1 or 30000*(p*p-Q**2)<=77**2*Q**2:return
        g=w.B[1][0];need(g<INF,'diameter ball')
        z=inv(2*(Q**2//g)-hi(w.shape.L[0]),True)
        e=min(N,b+z)
        need(lo(h)+lo(e)>=Q,'first axial projection')
        need(100*p*(hi(R-h)+hi(max(0,R-e)))<=154*Q**2,'first lateral projection')
    name='cyb'+str(m)
    with open('proof/'+name+'.cert','rb') as f:replay(name,f,(plan,None,keep),FanCheck)
if __name__=='__main__':
    for name in sys.argv[1:]:cylinder(int(name))
