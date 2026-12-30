"""Optional acceleration for the same integer comparisons as replay_sext.

The caller must explicitly pass the object built solely from replay_kernel.c.
No generated geometry, trigonometry or table files are used.
"""
import ctypes as c
from functools import cache
from replay_high import high_rule
from replay_clean33 import Clean,Unbranched
import replay_sext as base
from replay_sext import Q,M,R,N,D,angles,cap,lo,hi,need

I=c.c_longlong;V=c.POINTER(I)
def pack(seq):
    vals=list(seq)
    need(all(isinstance(v,int) and -(1<<62)<v<(1<<62) for v in vals),'signed data')
    return (I*len(vals))(*vals)
@cache
def table():
    return pack(f(t) for f in (lo,hi)+tuple((lambda a:lambda t:cap(a,t))(j) for j in range(5))
                for t in range(N+1))
@cache
def grid(t,n):
    z=[0,t]
    for phi in (range(2,90,2) if n==12 else angles[:7 if n==2 else 15]):
        for a in (t-phi*D,t+phi*D):
            if -R<=a<=N:z.append(a)
    z=tuple(dict.fromkeys(z))
    return z,pack(z)

def install(path,verify=False):
    lib=c.CDLL(path)
    lib.high_support.argtypes=(V,V,V,V,I)
    lib.balance.argtypes=(V,V,I,V,I)
    lib.high_support.restype=lib.balance.restype=c.c_int
    need(c.sizeof(I)==8 and N==2880 and D==16 and Q==10000000,'scaling')
    stats=dict(angles=0,strips=0,comparisons=0)
    g=table()
    def lower(check,original,t,n):
        d=check.shape
        if type(d) is not Unbranched:return original
        need(check.steps==(3,3) and d.children==((0,0),(1,1)),'scope of accelerated support')
        A,B=d.spheres
        p=[d.L[0],d.U[0],d.L[2],d.U[2],d.U[1],*d.bend,*check.B[0],
           len(A[1]),len(B[1]),*A[0],*B[0]]
        need(len(p)==16 and max(p[:5])<=N and min(p[:5])>=0 and min(p[10:12])>0,'metadata')
        for block in [A,B]:
            for den,a,b,u,v in block[1]:
                need(den==4*Q-a and 0<a<4*Q and 0<=b<=8*Q and 0<=u<=1000*Q and 0<=v<=1000*Q,'sphere bounds')
                p.extend((den,a,b,u,v))
        zs,vec=grid(t,n);out=(I*len(zs))()
        need(lib.high_support(g,pack(p),vec,out,len(zs))==1,'integer support')
        w=dict(zip(zs,out))
        stats['angles']+=len(zs)
        if verify:
            for z,u in w.items():
                r=original(z)
                need(r==u,'different support '+str((z,u,r,p[:16])))
                stats['comparisons']+=1
        return w.__getitem__
    def strips(chain,end,plus,minus,n,eta,cut):
        if end>20*Q or not plus or not minus or n>1000:return False
        if any(max(abs(a),abs(b))>1000*Q for a,b in plus+minus):return False
        lp=pack(z for e in plus for z in e);lm=pack(z for e in minus for z in e)
        for j,((h,f),(a,b)) in enumerate(zip(chain,chain[1:])):
            if end<h:continue
            last=int(j==len(chain)-2)
            vec=pack((h,f,a,b,cut if not j else eta[j-1],0 if last else eta[j],last,end,n))
            if lib.balance(vec,lp,len(plus),lm,len(minus))!=1:return False
            stats['strips']+=1
        return True
    def checked_strips(chain,end,plus,minus,n,eta,cut):
        res=strips(chain,end,plus,minus,n,eta,cut)
        if verify:
            base._integer_strips=None
            try:
                try:base.blade_grid(chain,end,plus,minus,n,eta,cut);old=True
                except ValueError:old=False
            finally:base._integer_strips=checked_strips
            need(res==old,'strip comparison mismatch')
            stats['comparisons']+=1
        return res
    base._integer_support=lower
    base._integer_strips=checked_strips
    return stats
