"""Two actual tips with all edge cosines relaxed by one rational tolerance.
This is a necessary condition only, independent of any shortcut claim.
"""
from replay_parent import *
from replay_map import lines,load
LEVEL=20000
@cache
def tilted(k,t,u):
    n=up(k*u*N*pd,pl*Q)
    return min(cap(k,t)+loss(k,u),up((2*Q**2+u*u)**k*cap(k,t+n),(2*Q**2)**k))
def loss(k,u):
    return up((Q+u)**k-Q**k,Q**(k-1))
def robust(rows,u):
    need(0<u<=Q//100,'relaxation')
    L1=loss(1,u);L7=loss(7,u)
    need(3*u*(Q+L7)<Q*Q and 3*L1<Q,'exclude angles beyond 90')
    cells=[(0,R,0,Q+u)];hist=Counter()
    for j,row in enumerate(vals(rows),1):
        need(cells,'extra radial data')
        a,b,l,h=cells.pop()
        t=max(l,Q*Q//(3*tilted(7,b,u)))
        r=min(h,hi(a)+u)
        if row==(3,):
            need((b<=48*D and 100*t>=68*Q) or (b<=36*D and 100*t>=61*Q),'outside the target halo')
            hist['retained']+=1;continue
        k,p,n,g=row
        if k in (-1,-2):
            need(n==g==0,'split code')
            if k==-1:
                need(a<p<b,'strict angular cut')
                cells.extend(((p,b,l,h),(a,p,l,h)))
            else:
                need(l<p<h,'strict radial cut')
                cells.extend(((a,b,p,h),(a,b,l,p)))
            hist['split']+=1
        elif not k:
            need((p,n,g)==(0,0,0) and (t>r or 3*r*tilted(7,b,u)<Q**2),'nonempty')
            hist['empty']+=1
        elif k in (1,2):
            need(0<t<=r,'two nonzero tips')
            def S(z):
                d=max(abs(a-z),abs(b-z))
                if k==1:return max(tilted(1,abs(z),u),up(r*tilted(7,d,u),Q))
                return max(tilted(7,abs(z),u),up(Q*tilted(1,d,u),t))
            check_axis(a,b,t if k==1 else Q**2//r,p,n,g,S)
            hist['root' if k==1 else 'child']+=1
        else:raise ValueError('radial command')
    need(not cells,'uncovered radial interval')
    return hist

def recipients():
    p=load('rooted13')
    hits=[]
    for line in lines('proof/intersection4.tsv'):
        i=int(line.split()[4]);f=p[i]
        for j in range(1,13):
            if f[j]!=0:continue
            possible=True
            for v in range(1,13):
                a=0
                while v not in (0,j):v=f[v];a+=1
                if a>(1 if v==0 else 7):possible=False;break
            if possible:hits.append((i,j))
    need(len({e for e,j in hits})==len(hits),'two eligible children')
    return hits
def certified():
    need(lines('proof/radius7.unit')==[str(LEVEL)],'unit record')
    u=LEVEL
    need(u==LEVEL,'fixed cosine slack')
    z=robust(Path('proof/radius7.cert').read_bytes(),u)
    v=recipients()
    need(lines('proof/parents7.tsv')==[str(i)+'\t'+str(j) for i,j in v],'radial coverage ledger')
    need(len(v)==77,'radial recipients')
    print('PASS radial outside E1',u,'/',Q,'cosine floor -u/sqrt(Q^2+u^2)',dict(z),'hits',len(v))
if __name__=='__main__':certified()
