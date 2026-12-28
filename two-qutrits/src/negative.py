"""Negative tests. Faults are injected in memory only."""
from fractions import Fraction as F
from pathlib import Path
from copy import deepcopy
from contextlib import redirect_stdout
import io
import form,verify,spectral,fiber,design
def reject(name,f):
    try:
        with redirect_stdout(io.StringIO()):f()
    except (TypeError,ValueError) as e:
        print('PASS rejected',name,str(e)[:110])
    else:raise AssertionError(('accepted invalid input',name))
def run():
    reject('non-integral rational',lambda:verify.integers([[F(1,3)]]))
    reject('non-integer bool',lambda:verify.integers([[True]]))
    for z in [4,5,6]:
        v=verify.Verifier(z,'round')
        data=verify.read(z,'caps0')
        bad=deepcopy(data[1])
        bad[3][3]=-1
        reject('negative multiplier '+str(z),lambda:v.cap(0,bad))
        bad=deepcopy(data[0])
        bad[2].pop()
        reject('missing identity '+str(z),lambda:v.cap(0,bad))
        reject('coverage gap '+str(z),lambda:verify.cover(z,[[[1,0,0],1,[],[]]],False))
        A=v.cap(0,data[0])
        A[0]=-abs(A[0])-1
        for m in ['round','det']:
            v.method=m
            reject(m+' nonpositive block '+str(z),lambda:v.accept(A,'fault'))
        a,b=verify.read(z,'fiber')
        V=[tuple(p) for p,_,_ in a]
        T=[tuple(tuple(p) for p in t) for t in b]
        reject('missing triangle '+str(z),lambda:fiber.check_mesh(z,V,T[1:]))
        reject('double triangle '+str(z),lambda:fiber.check_mesh(z,V,T+T[1:2]))
        g,p=deepcopy(verify.SCHEDULE[z])
        g[0]=g[-1]
        reject('false schedule '+str(z),lambda:spectral.connect(z,(g,p)))
        reject('false spectral lower bound '+str(z),lambda:spectral.scalar(z,F(1,4)))
    original=design.target
    def corrupted(i,j,p,q):
        l,r,n=original(i,j,p,q)
        return l,r,n+int(i==j==p==q==0)
    design.target=corrupted
    try:reject('corrupted design tensor',design.check)
    finally:design.target=original
    print('PASS all injected faults rejected')
if __name__=='__main__':run()
