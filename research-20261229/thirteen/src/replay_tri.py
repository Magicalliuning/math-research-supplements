"""Standalone 3-marker checker. Python standard library, integers and Fraction only."""
from replay_parent import (need,up,lo,hi,cap,check_axis,D,Q,R,N,Path,cache,Counter)
from functools import lru_cache
from math import prod
from bisect import bisect_left,bisect_right
import sys
W=1024
INF=50*Q
@lru_cache(32768)
def cs(l,h):
    need(-3*R<=l<=h<=3*R,'arc')
    left=lo(max(abs(l),abs(h))) if max(abs(l),abs(h))<N else -Q
    right=Q if l<=0<=h else max(hi(min(abs(l),2*N-abs(l))),hi(min(abs(h),2*N-abs(h))))
    return left,right
@lru_cache(32768)
def sn(l,h):
    if l>=-R and h<=3*R:return cs(R-h,R-l)
    if l>=-3*R and h<=R:
        p,q=cs(R+l,R+h)
        return -q,-p
    return -Q,Q
@lru_cache(65536)
def mul(a,b):
    m=[v*w for v in a for w in b]
    return min(m)//Q,up(max(m),Q)
@cache
def negcos(top):
    f=hi if top else lo
    return [-f(t) for t in range(N+1)]
@lru_cache(65536)
def inv(v,top):
    if v<=-Q:return N
    if v>=Q:return 0
    k=bisect_left(negcos(top),-v)
    return k if top else k-1
def link(a,b):
    if max(a,b)>=INF:return INF
    return min(INF,up(a*b,Q))
def reciprocal(x):
    return min(INF,up(Q*Q,x)) if x>0 else INF
def envelope(ancestor,wing):
    @cache
    def h(t):
        v=cap(wing,t)
        if ancestor>=0:
            v=max(v,up(cap(ancestor,t+48*D)*100,68),up(cap(ancestor,t+36*D)*100,61))
        return v
    return h
BANDS=((0,36,121),(36,43,116),(43,48,113),(48,53,107),(53,58,99),(58,63,90),(63,68,84),(68,180,77))
need(BANDS[0][0]==0 and BANDS[-1][1]==180 and all(a[1]==b[0] for a,b in zip(BANDS,BANDS[1:])), 'bands')
def band_profile(k,w):
    out=[];prev=0
    for t in range(N+1):
        # R in units of |T|, longitudinal d>=1, transverse v<=w/100, norm<=185/100.
        y=up(w*hi(R-t),100)-((100 if t<=R else 185)*lo(t)//100)
        prev=max(prev,min(185*Q//100,y))
        out.append(max(prev,cap(k,t)))
    return out.__getitem__
def band(token):
    need(token[:-1] in ('early','late') and token[-1] in '01234567','unknown band')
    return BANDS[int(token[-1])]
def profiles(token):
    # Specific assumptions of each closure are bound to the token.
    if token=='c022':
        return (envelope(0,2),lambda z:cap(2,z),lambda z:cap(4,z)),(1,2),6
    a,b,w=band(token)
    if token.startswith('early'):
        return (lambda z:cap(0,z),lambda z:cap(1,z),lambda z:cap(6,z)),(1,2),6
    return (band_profile(1,w),lambda z:cap(2,z),lambda z:cap(4,z)),(2,2),7
class Contradiction(Exception):pass
class Shape:
    def __init__(self,box,profiles):
        (a,b),(c,d),(s,t)=box
        self.bend=s*Q//W,up(t*Q,W)
        m,n=self.dot(a,b,c,d)
        self.L=a,max(0,a-d,c-b,inv(n,False)),c
        self.U=b,min(N,b+d,inv(m,True)),d
        self.fast={}
        self.distances={}
        self.H=profiles
        self.cols=None
    def dot(self,l,h,v,w):
        a,b=mul(cs(l,h),cs(v,w))
        x,y=mul(self.bend,mul(sn(l,h),sn(v,w)))
        return max(-Q,a-y),min(Q,b-x)
    def col(self,i,j,z):
        key=(i,j,z)
        if key in self.fast:return self.fast[key]
        k=3-i-j
        p=i+j-1;t=i+k-1;r=j+k-1
        L=self.L;U=self.U
        a=abs(z);b=min(N,max(abs(L[p]-z),abs(U[p]-z)))
        v=min(N,U[t]+a,U[r]+b)
        if p!=1:
            l,h=(z,z) if i==1 else (L[p]-z,U[p]-z)
            m,_=self.dot(l,h,L[2-p],U[2-p])
            v=min(v,inv(m,True))
        elif 0<z<=L[1] and U[1]<N:
            if max(U[t],U[r])<=R:v=min(v,max(U[t],U[r]))
            w=mul(sn(L[p]-z,U[p]-z),cs(L[t],U[t]))[0]+mul(sn(z,z),cs(L[r],U[r]))[0]
            x,y=sn(L[p],U[p])
            if x>0:v=min(v,inv(w*Q//(y if w>=0 else x),True))
        d=[0]*3;d[i]=a;d[j]=b;d[k]=v
        self.distances[key]=d
        c=tuple(f(x) for f,x in zip(self.H,d))
        p=tuple(max(0,lo(x)) for x in d)
        self.fast[key]=c,p
        return c,p
    def axes(self):
        if self.cols is None:
            self.cols=[]
            for i,j in ((0,1),(0,2),(1,2)):
                z=self.L[i+j-1]
                for t in (0,z,z//2,z//3,2*z//3,10*D,20*D,30*D,40*D,-10*D,z+10*D,z+20*D,z//4,3*z//4):
                    if t<R:self.cols.append(self.col(i,j,t))
        return self.cols
class Check:
    def __init__(self,shape,quarter=True):
        self.quarter=quarter
        self.shape=shape
        self.B=[[Q if i==j else INF for j in range(3)] for i in range(3)]
    def close(self):
        b=self.B
        for k in range(3):
            for i in range(3):
                for j in range(3):
                    b[i][j]=min(b[i][j],link(b[i][k],b[k][j]))
        if any(min(row)<=0 or row[i]<Q for i,row in enumerate(b)):raise Contradiction
    def tighten(self,i,j,x):
        if x<self.B[i][j]:
            self.B[i][j]=x
            self.close()
    def begin(self,box,steps,skip):
        l=self.shape.L;u=self.shape.U;b=self.B
        if u[1]<l[1]:raise Contradiction
        for i,d in enumerate(steps):
            z=l[2*i];need(1<=d<=12,'bad length')
            b[i][i+1]=hi(z) if d==1 else up(Q+hi(z),2) if d==2 else cap(d-1,N-z)
            if (skip>>i)&1:b[i+1][i]=reciprocal(lo(u[2*i]))
        if skip&4:b[2][0]=reciprocal(lo(u[1]))
        self.close()
        for (i,j),(g,h) in zip(((0,1),(1,2)),box[3:]):
            self.tighten(i,j,h)
            if g:self.tighten(j,i,reciprocal(g))
    def sweep(self):
        G=self.shape.H;u=self.shape.U;B=self.B
        ext=[]
        for f,t in ((G[0],u[1]),(G[1],u[2])):
            z=f(t);v=f(min(N,t+5*D))
            ext.append(min(4*z,max(3*z,up(68*v,25))))
        if hasattr(self.shape,"outside"):ext=self.shape.outside()
        for _ in range(2):
            if self.quarter:
                for i in range(3):self.tighten(i,2,max(link(B[i][k],ext[k]) for k in range(2)))
            for c,p in self.shape.axes():
                for k in range(3):
                    if p[k]<=3*c[k]:continue
                    x=(k+1)%3;y=(k+2)%3
                    for i,b in enumerate(B):
                        if (b[x]>=INF and c[x]) or (b[y]>=INF and c[y]):continue
                        self.tighten(i,k,up(3*max(b[x]*c[x],b[y]*c[y]),p[k]))
    def use(self,idx,t,n,tag,v):
        i,j=divmod(idx,3)
        need(0<=i<3 and i!=j and max(self.B[i])<INF and 0<=v<=self.B[i][j],'ray index or norm')
        def S(z):
            c=self.shape.col(i,j,z)[0]
            return up(max(a*r for a,r in zip(c,self.B[i])),Q)
        r=v or (Q*Q//self.B[j][i] if self.B[j][i]<INF else 0)
        q=i+j-1
        check_axis(self.shape.L[q],self.shape.U[q],r,t,n,tag,S)
        if not v:raise Contradiction
        self.tighten(i,j,v)
    def leaf(self,box,steps,skip,w):
        roundno=-1;pos=0
        try:
            self.begin(box,steps,skip)
            while pos<len(w):
                r=w[pos];pos+=1
                stage=-1-r if r<0 else r
                need(roundno<=stage<=roundno+1 and stage<=80,'sweep index')
                if stage>roundno:self.sweep();roundno=stage
                need(r>=0 and pos+5<=len(w),'unjustified close')
                row=w[pos:pos+5];pos+=5
                self.use(*row)
        except Contradiction:
            need(pos==len(w),'trailing instructions')
            return
        raise ValueError('open leaf')
def read(token,data,partial=False):
    H,S,K=profiles(token)
    @lru_cache(256)
    def shape(bo):return Shape(bo,H)
    start=((0,R*S[0]),(0,R*S[1]),(-W,W),(0,Q),(0,Q))
    early=token.startswith('early')
    if early or token.startswith('late'):
        a,b,w=band(token)
        q=int(early)
        start=start[:q]+((a*D,b*D),)+start[q+1:]
    stack=[start];counts=Counter();vol=0
    for i,row in enumerate(data,1):
        try:
            need(row.endswith(b'\n') and stack,'trailing or partial')
            a,*s=row[:-1].decode('ascii').split()
            w=list(map(int,s))
            need(row==(' '.join([a]+list(map(str,w)))+'\n').encode(),'syntax')
            box=stack.pop()
            if a=='S':
                j,p=w
                need(0<=j<5,'split dimension')
                l,u=box[j];need(l<p<u,'split')
                for b in [(p,u),(l,p)]:stack.append(box[:j]+(b,)+box[j+1:])
                counts['splits']+=1
            elif a in ('C','K'):
                work=box
                if early:
                    m=band(token)[2];x=hi(R-box[0][1])
                    g,h=box[3]
                    if a=='K':
                        need(not w and 185*g>=100*Q and m*g>=100*x,'retention')
                    else:
                        h=min(h,max(up(100*Q,185),up(100*x,m)))
                        need(g<=h,'conditional radius')
                        work=box[:3]+((g,h),box[4])
                else:need(a=='C','unknown action')
                if a=='C':Check(shape(box[:3]),not early).leaf(work,S,K,w)
                counts['leaves']+=1;counts['ray commands']+=len(w)//6
                vol+=prod(u-l for l,u in box)
            else:raise ValueError('command')
        except Exception as e:raise ValueError((i,row[:170],box if i>1 else start,str(e))) from e
    if partial:return dict(counts)
    need(not stack and vol==prod(u-l for l,u in start),'incomplete partition')
    print('PASS',token,dict(counts),'weighted grid volume',vol,flush=True)
if __name__=='__main__':
    for tok in sys.argv[1:]:
        with open('proof/'+tok+'.cert','rb') as f:read(tok,f)
