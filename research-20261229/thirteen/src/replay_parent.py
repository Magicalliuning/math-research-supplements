"""Independent integer/rational reader of the predecessor halo and of 2-contact cuts.
No shared objects, persisted trigonometric tables or generator imports.
"""
from fractions import Fraction
from functools import cache
from collections import Counter
from pathlib import Path
from math import factorial
def need(b,why):
    if not b:raise ValueError(why)
Q=10**7;D=16;R=90*D;N=2*R;M=3*Q
def up(a,b):
    need(b>0,'nonpositive divisor')
    return -(-a//b)
def atan(s):
    z=sum(Fraction((-1)**i,(2*i+1)*s**(2*i+1)) for i in range(20))
    return z,z+Fraction(1,41*s**41)
pl=3141592653589793238462643
pd=10**24
a,b=atan(5);d,e=atan(239)
need(pl< (16*a-4*e)*pd < (16*b-4*d)*pd <pl+1,'Machin pi')
def series(n,d,k):
    # Taylor polynomial as a single rational using integer Horner evaluation.
    a=n*n;b=d*d;res=(-1)**k
    u=1;v=1
    for j in reversed(range(k)):
        u*=b;v*=(2*j+2)*(2*j+1)
        res=res*a+((-1)**j)*u*v
    return res,u*v
@cache
def trig(t,d,exp=1):
    need(0<=t<=d and exp>=1,'trig domain')
    if t*2>d:
        if exp>1:return (0,0)
        l,h=trig(d-t,d);return -h,-l
    if t*2==d:return (0,0)
    i,j=series((pl+1)*t,pd*d,13);v,w=series(pl*t,pd*d,12)
    return (Q*i**exp//j**exp,up(Q*v**exp,w**exp))
@cache
def lo(t):return trig(abs(t),N)[0]
@cache
def hi(t):return trig(abs(t),N)[1]
@cache
def cap(k,t):
    need(t>=0 and 0<=k<=12,'support')
    return max(0,trig(N-min(t,N),N*(k+1),k+1)[1])
def vals(a):
    need(len(a)>0 and a[-1:]==b'\n' and b'\r' not in a,'bad line endings')
    for r in a[:-1].decode('ascii').split('\n'):
        q=tuple(int(v) for v in r.split())
        need(' '.join(map(str,q))==r and len(q)>0,'lexical')
        yield q
def integral(l,h,x,y):
    return (h-l)*((h+3*l)*x*x+2*(h+l)*x*y+(l+3*h)*y*y)
def cert_ray(a,b,w,pos,neg,n):
    need(0<b<Q and 0<w<8*Q and pos and neg and 0<=a<2*Q,'ray data')
    for u,s in pos+neg:need(u>=0 and s>=0,'nonincreasing bound')
    def line(lines,x):
        return min(lines,key=lambda e:e[0]*M-e[1]*x)
    def y(e,x):return up(M*e[0]-e[1]*x,M)
    def dist(x,e):return ((M+x)*w-3*(Q-b)*y(e,x))//M
    def far(x,e):return up((M+x)*w+3*(Q-b)*y(e,x),M)
    need(dist(Q,line(pos,Q))>0,'unseparated contact')
    end=3*a
    for _ in range(3):
        c,d=line(pos,end);f,g=line(neg,end)
        if M*(c+f)>=end*(d+g):break
        end=up(M*(c+f),d+g)
    if end<Q:return
    left=right=0
    for j in range(n):
        l=b+(Q-b)*j//n;h=b+(Q-b)*(j+1)//n
        p=line(pos,(l+h)//2)
        i=dist(l,p);k=dist(h,p)
        if k<=0:continue
        if i<0:l+=up(-i*(h-l),k-i);i=0
        left+=integral(l,h,i,k)
    for j in range(n):
        l=Q+(end-Q)*j//n;h=Q+(end-Q)*(j+1)//n
        p=line(pos,(l+h)//2);q=line(neg,(l+h)//2)
        if dist(l,p)<0:p=line(pos,l)
        i=dist(l,p);k=dist(h,p)
        need(min(i,k)>=0,'lower chord')
        right+=integral(l,h,max(i,far(l,q)),max(k,far(h,q)))-integral(l,h,i,k)
    need(left>right,'contact moment')
angles=(8,15,24,35,48,62,78,4,12,19,29,41,54,70,85)
def check_axis(l,u,v,t,n,tag,S):
    need(0<=l<=u<=N and abs(t)<R and n in (2,3,4,5,6) and tag in (0,1),'tilt fields')
    s=S(t)
    if 3*s<lo(t):return
    d=max(abs(l-t),abs(u-t))
    need(d<R and l>0 and v>0,'contact angle')
    b=min(Q-1,v*lo(d)//hi(t))
    w=(b*lo(t)//Q)*min(lo(R-l),lo(R-u))//hi(max(0,l-t,t-u))
    def sides(sign):
        r=[]
        for f in angles[:15 if tag else 7]:
            z=t+sign*f*D
            if abs(z)>R:continue
            i=up(hi(t)*S(z),lo(R-f*D));j=lo(t)*lo(z)//hi(R-f*D)
            if max(i,j)<=1000*Q:r.append((i,j))
        return r
    cert_ray(up(s*Q,lo(t)),b,w,sides(-1),sides(1),n)
def verify(raw):
    todo=[(0,R,0,Q)];hist=Counter()
    for row in vals(raw):
        need(todo,'trailing command')
        l,u,g,h=todo.pop()
        x=max(g,Q*Q//(3*cap(7,u)));r=min(h,hi(l))
        if row==(3,):
            need((u<=48*D and 100*x>=68*Q) or (u<=36*D and 100*x>=61*Q),'invalid retained halo')
            hist['retained']+=1
            continue
        need(len(row)==4,'arity')
        op,t,n,tag=row
        if op in (-1,-2):
            need(not (n or tag),'split syntax')
            if op==-1:
                need(l<t<u,'angle split')
                todo.extend(((t,u,g,h),(l,t,g,h)))
            else:
                need(g<t<h,'radial split')
                todo.extend(((l,u,t,h),(l,u,g,t)))
            hist['split']+=1
        elif op==0:
            need(row==(0,0,0,0) and (x>r or 3*r*cap(7,u)<Q**2),'empty band')
            hist['empty']+=1
        elif op==1:
            def S(z):return max(cap(1,abs(z)),up(r*cap(7,max(abs(l-z),abs(u-z))),Q))
            check_axis(l,u,x,t,n,tag,S)
            hist['ray/axis']+=1
        else:raise ValueError('unknown op')
    need(not todo,'truncated halo')
    return hist
def main():
    raw=Path('proof/parent7.cert').read_bytes()
    print('PASS E1 / descendant depth 7, angle <=48 deg and ratio >=68/100 OR angle <=36 deg and ratio >=61/100',dict(verify(raw)))
    for z in (raw[:-1],b'3\n',raw+b'3\n',raw.replace(b'1 30 4 1\n',b'1 30 4 9\n',1)):
        try:verify(z)
        except ValueError as e:print('REJECT',e)
        else:raise ValueError('mutation not rejected')
if __name__=='__main__':main()
