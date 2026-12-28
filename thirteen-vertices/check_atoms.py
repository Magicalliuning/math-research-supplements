"""Exact polynomial identities for the two-deep-vertex formulas."""
from fractions import Fraction as F
from math import comb
from pathlib import Path
import sys

def multiply(p,q):
    out=[F(0)]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):out[i+j]+=x*y
    return out

def integral(v,L,R):
    return sum(x*(R**(i+1)-L**(i+1))/(i+1) for i,x in enumerate(v))

def calc(c,a,b):
    h=1+c;s=a-c;d=b-c
    J1=h*h*s*(a+3*c)
    J2=h*(8*c*h*s+(4*c+3*h)*s*s+2*s**3)
    mixed=J1+h*(1+a)*d*(a+b+2*c)
    atoms=(1+a)*(1+b)*h*(a+b+c-1)+1-(6*c*c+8*c**3+3*c**4)
    z=[0,12]
    q=multiply(multiply(z,[h*a,-h]),[1,1])
    w=multiply(multiply(z,[h*a,-h]),[h*a,-h])
    if integral(w,c,a)!=J1*s*s:raise ValueError('one')
    if 2*s*integral(q,c,a)-integral(w,c,a)!=J2*s*s:raise ValueError('two')
    if mixed!=atoms or not J1<=mixed<=J2:raise ValueError('rank')
    return J1,mixed,J2

def make():
    rows=[]
    for i in range(5):
        for j in range(6):
            for k in range(6):
                c=F(1,3)+F(i,50);a=c+F(j,40);b=c+F(k,5)*(a-c)
                vals=calc(c,a,b)
                rows.append('\t'.join(map(str,(c,a,b,*vals)))+'\n')
    return ''.join(rows).encode('ascii')

def validate(data,ref):
    if data!=ref:raise ValueError('different values')

if __name__=='__main__':
    op,name=sys.argv[1:]
    ref=make()
    if op=='build':Path(name).write_bytes(ref)
    elif op!='replay':raise ValueError('operation')
    raw=Path(name).read_bytes()
    validate(raw,ref)
    print('grid',len(raw.splitlines()))
    for key,s in [('empty',b''),('first',raw.split(b'\n',1)[1]),('extra',raw+b'\n'),('round',raw.replace(b'1/3',b'333/1000',1)),('tail',raw[:-1])]:
        try:validate(s,ref)
        except ValueError:print('REJECT',key)
        else:raise ValueError('accepted '+key)
