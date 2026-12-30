"""Independent checker for two-step, directionally restricted branches.
All trigonometric and contact moment bounds come from the pure Python checkers.
"""
from replay_tri import *
def bare(k):return lambda t:cap(k,t)
def settings(tok):
    default=((0,Q),(0,Q))
    j=int(tok[-1]);kind=tok[:-1]
    def make(f,g,h,m,n,k,wa=-1,wb=-1,quarter=True):
        return (f,g,h),(m,n),k,(wa,wb),quarter
    if tok=='w0240':
        return make(envelope(0,2),bare(0),bare(4),1,2,6,-1,2),None,None
    a,b,v=BANDS[j]
    if kind=='front2_':
        return make(bare(0),bare(2),bare(6),1,2,2,quarter=False),(1,a,b),v
    if kind=='t2_':
        return make(band_profile(1,v),bare(1),bare(4),2,2,7,1,2),(0,a,b),None
    if kind=='wing':
        return make(band_profile(1,v),bare(2),bare(4),2,2,7,1),(0,a,b),None
    raise ValueError('unbound rule')
class Limited(Shape):
    def __init__(self,box,profiles):
        super().__init__(box,profiles)
        self.middle=[None,None,None]
    def prepare(self,box,B,wings):
        for i,k in enumerate(wings):
            if k<0:continue
            rho=0 if B[i+1][i]>=INF else Q**2//B[i+1][i]
            rho=max(rho,box[3+i][0])
            a=self.L[2*i]
            theta=inv(2*rho-hi(a),True)
            u=hi(max(0,a-theta)//2)
            need(u>0,'positive norm bound')
            phi=inv(rho*Q//u,True)
            self.middle[i]=k,theta,u,phi
    def bounded(self,i,t,v):
        base=self.H[i](t)
        if self.middle[i] is None:return base
        k,theta,u,phi=self.middle[i]
        d=(lo(t)+lo(min(N,v+theta)))//2
        s=cap(k+1,t)
        s=min(s,up(u*cap(k,min(N,v+phi)),Q))
        if k==0:s=min(s,max(0,-d))
        elif k==1:s=min(s,up(u-d,2))
        else:s=min(s,up(u*cap(k,inv(d*Q//u,True)),Q))
        return max(base,s)
    def col(self,i,j,z):
        if (i,j,z) in self.fast:return self.fast[i,j,z]
        c,p=super().col(i,j,z)
        # A column carries the angular bounds even when its positive support is zero.
        d=self.distances[i,j,z]
        r=tuple(self.bounded(k,d[k],d[(k+1)%3]) for k in range(3))
        self.fast[i,j,z]=r,p
        return r,p
    def outside(self):
        v=[]
        for k in range(2):
            t=self.U[k+1]
            y=self.U[2] if k==0 else 0
            a=self.bounded(k,t,y);b=self.bounded(k,min(t+5*D,N),min(y+5*D,N))
            v.append(min(4*a,max(3*a,up(68*b,25))))
        return v
class BranchCheck(Check):
    def __init__(self,box,plan):
        H,self.steps,self.skip,self.wings,quarter=plan
        plain=Limited(box[:3],H)
        super().__init__(plain,quarter)
    def begin(self,box,steps,skip):
        super().begin(box,steps,skip)
        self.shape.prepare(box,self.B,self.wings)
def replay(tok,rows,config=None,checker=BranchCheck,extra=()):
    plan,band,retain=settings(tok) if config is None else config
    H,steps,skip,wings,quarter=plan
    start=[(0,min(N,R*m)) for m in steps]+[(-W,W),(0,Q),(0,Q)]
    if band:
        j,l,h=band;start[j]=l*D,h*D
    start=tuple(start)+tuple(extra)
    for m,k in zip(steps,wings):need(k<0 or m==2,'branch length')
    stack=[start];count=Counter();mass=0
    for line,row in enumerate(rows,1):
        need(stack,'extra data')
        box=stack.pop()
        try:
            op,*rest=row.decode('ascii').split()
            v=list(map(int,rest))
            need(row==(' '.join([op]+list(map(str,v)))+'\n').encode(),'command syntax')
            if op=='S':
                j,t=v
                need(0<=j<len(box),'dimension')
                a,b=box[j];need(a<t<b,'closed split')
                stack.extend([box[:j]+(part,)+box[j+1:] for part in [(t,b),(a,t)]])
                count['splits']+=1
                continue
            mass+=prod(u-l for l,u in box);work=box
            if callable(retain):
                work=retain(box,op,v)
                if work is None:count['inside']+=1;continue
            elif retain is not None:
                g,h=box[3]
                sn=hi(R-box[0][1])
                if op=='K':
                    need(not v and 185*g>=100*Q and retain*g>=100*sn,'retention')
                    count['inside']+=1;continue
                h=min(h,max(up(100*Q,185),up(100*sn,retain)))
                need(g<=h,'outside part')
                work=box[:3]+((g,h),box[4])
            need(op=='C','unknown')
            checker(work,plan).leaf(work,steps,skip,v)
            count['closed']+=1;count['rays']+=len(v)//6
        except Exception as exc:raise ValueError((tok,line,row[:130],box,str(exc))) from exc
    need(not stack and mass==prod(u-l for l,u in start),'unfinished cover')
    print('PASS',tok,dict(count),'volume',mass,flush=True)
if __name__=='__main__':
    for tok in sys.argv[1:]:
        with open('proof/'+tok+'.cert','rb') as f:replay(tok,f)
