"""Independent verification of continuous barycentric matrix certificates.
Newton interpolation on an affine chart; polarization by multisets, plus
an exact vertical-section proof of the support. Only Python integers/Fractions.
"""
from itertools import combinations,combinations_with_replacement
from functools import lru_cache
from fractions import Fraction as F
from math import factorial as fac,comb
from collections import Counter
from form import req,scatter,linear,I
def check_mesh(z,V,T):
    # Fibres: triangles can be in either orientation and have hanging vertices.
    def outer(s):
        if z==4:return 384,s
        if z==5:return 128,512
        if z==6:return 0,128
    lo={4:384,5:640,6:768}[z]
    req(len(V)==len(set(V)) and set(V)==set(x for tri in T for x in tri),'vertex census')
    for a,s,r in V:
        b,c=outer(s)
        req(a==1024 and lo<=s<=1024 and b<=r<=c,('outside mesh',a,s,r))
    xs=sorted(set(p[1] for p in V))
    req((xs[0],xs[-1])==(lo,1024),'mesh support')
    overlaps=0
    for tri in T:
        (_,s,r),(_,u,v),(_,w,y)=tri
        req((u-s)*(y-r)!=(w-s)*(v-r),'degenerate simplex')
    # Within a vertex-free vertical strip each nonempty section is an
    # interval with affine endpoints. Check equality at both strip edges.
    for left,right in zip(xs,xs[1:]):
        slices=[]
        for tri in T:
            a,b,c=sorted(tri)
            if a[1]>=right or c[1]<=left:continue
            segs=[]
            for (_,s,r),(_,u,v) in combinations((a,b,c),2):
                if s<=left and u>=right:
                    segs.append(tuple(F(r*(u-x)+v*(x-s),u-s) for x in (left,right)))
            req(len(segs)==2,'triangle slice')
            slices.append(tuple(sorted(segs)))
        prev=(outer(left)[0],outer(right)[0])
        for low,up in sorted(slices):
            req(prev==low and low[0]<=up[0] and low[1]<=up[1],'affine edge mismatch')
            prev=up
        req(prev==(outer(left)[1],outer(right)[1]),'strip gap')
        overlaps+=len(slices)
    return len(xs)-1,overlaps
def newton(n):
    # conversion of bivariate forward differences to ordinary powers,
    # multiplied by n! to keep all intermediate values integral
    powers=[(i,j) for i in range(n+1) for j in range(n+1-i)]
    fall=[[1]]
    for i in range(n):
        f=fall[-1]
        fall.append([x-i*y for x,y in zip([0]+f,f+[0])])
    matrix=[]
    for x,y in powers:
        row=[]
        for a,b in powers:
            t=sum(fall[i][x]*fall[j][y]*comb(i,a)*comb(j,b)*(-1)**(i+j-a-b)
                    *(fac(n)//(fac(i)*fac(j))) for i,j in powers if i>=max(x,a) and j>=max(y,b))
            row.append(t)
        for i,j in powers:
            req(sum(u*a**i*b**j for u,(a,b) in zip(row,powers))==fac(n)*int((i,j)==(x,y)),'Newton inverse')
        matrix.append(row)
    return powers,matrix
def compile_test_forms(v,n):
    p,mat=newton(n)
    samples=[v.node_forms((1,i,j)) for i,j in p]
    result=[]
    for row in mat:
        result.append([linear(zip(row,col,strict=True)) for col in zip(*samples,strict=True)])
    # Independent specialization at an off-grid point with a negative entry.
    for h,a,b in [(3,-2,1),(7,4,3)]:
        weights=[h**(n-i-j)*a**i*b**j for i,j in p]
        direct=v.node_forms((h,a,b))
        for e,col in zip(direct,zip(*result,strict=True),strict=True):
            req(linear(zip(weights,col,strict=True))==linear([(fac(n),e)]),'homogeneous degree')
    return p,[[tuple(e.items()) for e in row] for row in result]
def nodes(data,forms):
    tables={}
    for p,u,y in data:
        req(len(u)==15 and min(y)>=0,'invalid multiplier at vertex')
        coords=[]
        for forms_j in forms:
            A=[0]*744
            for t,form in zip([1]+u+y,forms_j,strict=True):
                if t:
                    for i,c in form:A[i]+=c*t
            coords.append(A)
        tables[tuple(p)]=coords
    return tables
@lru_cache(maxsize=30000)
def weights(t):
    # Polarize a monomial by assigning its indices to the labelled factors.
    poly={(0,0):1}
    for a,b,c in t:
        r={}
        for (i,j),u in poly.items():
            for x,y,v in [(i,j,a),(i+1,j,b),(i,j+1,c)]:
                r[x,y]=r.get((x,y),0)+u*v
        poly=r
    return [v*fac(i)*fac(j)*fac(len(t)-i-j) for (i,j),v in sorted(poly.items())]
def polar(m,Q):
    out=[0]*744
    for vertex,mult in Counter(m).items():
        i=m.index(vertex)
        for z,row in zip(weights(m[:i]+m[i+1:]),Q[vertex],strict=True):
            if z:
                w=z*mult
                for j,x in enumerate(row):
                    if x: out[j]+=w*x
    return out

def full(v,read,sample=False):
    from form import req
    z=v.z;n=2 if z==4 else 4
    data,raw=read(z,'fiber')
    T=[tuple(tuple(p) for p in tri) for tri in raw]
    V=[tuple(p) for p,u,y in data]
    strips,tiles=check_mesh(z,V,T)
    print('PASS zeta',z,'mesh vertices',len(V),'triangles',len(T),'vertical slabs',strips,'segments',tiles,flush=True)
    powers,forms=compile_test_forms(v,n)
    Q=nodes(data[:3] if sample else data,forms)
    print('PASS zeta',z,'field degree',n,'tests per node',len(forms[0]),'power bins',len(powers),flush=True)
    for p,u,y in (data[0],data[1],data[2]) if sample else (data[0],data[len(V)//2],data[-1]):
        # At a diagonal the unnormalised polar includes (n+1)! n!.
        d=v.node(tuple(p),u,y)
        req(polar((tuple(p),)*(n+1),Q)==[d.get(i,0)*fac(n)*fac(n+1) for i in range(744)],'specialization')
    start=v.checked
    seen=set()
    for k,tri in enumerate(T if not sample else [tuple(V[:3])]):
        for mon in combinations_with_replacement(sorted(tri),n+1):
            if mon in seen:continue
            v.accept(polar(mon,Q),('polar',k,mon))
            seen.add(mon)
        if k and k%300==0:print('... zeta',z,'triangle',k,'unique coefficients',len(seen),flush=True)
    print('PASS zeta',z,'polar matrices degree',n+1,'families',v.checked-start,flush=True)
    if not sample:req(v.checked-start=={4:8991,5:12102,6:1681}[z],'coefficient count')

