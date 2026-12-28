"""Integer indicator-integral tests for the two top-three projection formulas."""
from pair44 import *

def fm(x):
    return 6*x*x*M*M+8*x**3*M+3*x**4

def atom_cost(b,w,plus,minus,x,n):
    y=V-b;P=w*V
    u,s=line(plus,x)
    e,f=line(minus,x)
    d=max(0,M*(P-y*u)+x*(P+y*s))**2
    q=max(0,max(0,M*(P+y*e)+x*(P-y*f))**2-d)
    end=min(x,V)
    L=0;i=b
    for j in range(1,n+1):
        h=b+j*(end-b)//n
        v,z=line(plus,(i+h)//2)
        a=P-y*v;t=P+y*z
        g=max(i,ceildiv(-M*a,t))
        if g<h:L+=integral(g,h,a,t)
        i=h
    if x<=V:return L,0,d,q
    if not L:return 0,0,d,q
    u,s=line(plus,V)
    if M*(P-y*u)+V*(P+y*s)<=0:return 0,0,d,q
    R=0;i=V
    for j in range(1,n+1):
        h=V+j*(x-V)//n
        v,z=line(plus,(i+h)//2);e,f=line(minus,(i+h)//2)
        if M*(P-y*v)+i*(P+y*z)<=0:v,z=u,s
        e=max(e,ceildiv((z+f)*h,M)-v)
        R+=integral(i,h,P+y*e,P-y*f)-integral(i,h,P-y*v,P+y*z)
        i=h
    return L,R,d,q

def formula(a1,a2,a3,b,w,plus,minus,x,n=4):
    if not (a1>=a2>=a3>=0 and 0<b<V and w>0 and b<=x and n>=1):raise ValueError('range')
    if not plus or not minus or any(c<0 or s<0 for c,s in list(plus)+list(minus)):raise ValueError('lines')
    if x>V and x<3*a3:raise ValueError('third support not capped')
    A=max(x,3*a1);B=max(x,3*a2);C=max(x,3*a3)
    weight=(M+A)*(M+B)*(M+C)*max(0,A+B+C-M)
    L,R,d,q=atom_cost(b,w,plus,minus,x,n)
    if x<=V:
        return L*(M+x)**2+(M**4-fm(x))*d-weight*q
    weight+=M**4-fm(x)
    if weight<0:raise ValueError('tail weight')
    return (L-R)*(M+x)**2-weight*q

def attempt(a1,a2,a3,b,w,plus,minus,n=4):
    if not 0<b<V or w<=0:return False
    if a1+a2+a3<V:return True
    for t in (V,max(b,3*a3),max(V,3*a2)):
        if formula(a1,a2,a3,b,w,plus,minus,t,n)>0:return True
    return False
