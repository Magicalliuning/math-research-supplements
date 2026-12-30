"""Exact checks for a graph made of two pieces at the last two vertices.
Use only in-slot search logs. No graph file is trusted. Python standard library.
"""
import argparse
from copy import deepcopy
import json
from math import comb
import sys
from verify_exact_rational import (build as local_build, verify as old_verify,
                                   component_count, size_polynomial, unique_pairs,
                                   require, edge_order)

def conv(p,q):
    out = [0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):
            out[i+j] += x*y
    return out

def tree_number(n,edges):
    a = [[0]*(n-1) for _ in range(n-1)]
    for u,v in edges:
        if v<n-1:
            a[v][v]+=1
            a[u][v]-=1
            a[v][u]-=1
        a[u][u]+=1
    prev=1
    for k in range(n-2):
        require(a[k][k]>0,"nonpositive principal pivot")
        for i in range(k+1,n-1):
            for j in range(k+1,n-1):
                a[i][j],rem=divmod(a[k][k]*a[i][j]-a[i][k]*a[k][j],prev)
                require(rem==0,"Bareiss remainder")
        prev=a[k][k]
    return a[-1][-1]

def check_shape(n,k,edges):
    require(type(n) is int and 13<=n<=26 and type(k) is int and 3<=k<=12
            and 3<=n-k-2<=12,"order/split")
    require(type(edges) is list and len(edges)>0,"edges")
    for e in edges:
        require(type(e) is list and len(e)==2 and all(type(i) is int for i in e)
                and 0<=e[0]<e[1]<n,"endpoints")
        require(not (e[0]<k<=e[1]<n-2),"edge across cut")
    require(all(x<y for x,y in zip(edges,edges[1:])),"edge order/duplicate")

def local(n,k,edges,side):
    vs = [n-2,n-1] + list(range(0,k) if side==0 else range(k,n-2))
    loc = {v:i for i,v in enumerate(vs)}
    L = sorted(sorted([loc[x],loc[y]]) for x,y in edges if x in loc and y in loc
               and x<n-2)
    card=len(vs)
    r = local_build(card,L)
    plus = local_build(card,[[0,1]]+L)
    for X in (r,plus):
        require(X["connected"]==component_count(card,X["edges"]),"block recurrence")
    p,q=r["by_size"],plus["by_size"]
    require(p[0]==q[0]==0,"block constant")
    w=[q[j]-x for j,x in enumerate(p[1:]+[0],1)]
    b=[x-y for x,y in zip(w,p)]
    require(min(w+b)>=0 and sum(b)>0 and sum(p)>0,"terminal profiles")
    m=len(L)
    require(1<<(m-1)<sum(w)<1<<m,"wired interval")
    return dict(size=card,edges=L,m=m,C=sum(p),Y=sum(w),B=sum(b)),w,b

def full_poly(n,k,edges):
    # A full graph DP in which all internal vertices of the first piece
    # are forgotten before scanning the second. Counts are separate Python ints.
    t1=[e for e in edges if e[0]<k]
    t2=[e for e in edges if k<=e[0]<n-2]
    end=[e for e in edges if e[0]==n-2]
    order=list(edge_order(n,t1))+list(edge_order(n,t2))+[tuple(e) for e in end]
    require(sorted(list(e) for e in order)==edges,"bad edge order")
    m=len(order)
    last=[-1]*n
    for i,(x,y) in enumerate(order):
        last[x]=last[y]=i
    require(min(last)>=0,"isolates")
    states={tuple(1<<v for v in range(n)):[1]}
    for idx,(x,y) in enumerate(order):
        nxt={}
        keep=sum(1<<v for v in range(n) if last[v]>idx)
        for parts,poly in states.items():
            l=next(z for z in parts if z & (1<<x))
            r=next(z for z in parts if z & (1<<y))
            join=parts if l==r else tuple(z for z in parts if z!=l and z!=r)+(l|r,)
            for add,blocks in enumerate((parts,join)):
                if idx==m-1:
                    if len(blocks)>1:continue
                    key=()
                else:
                    key=tuple(sorted(z&keep for z in blocks))
                    if not key[0]:continue
                dest=nxt.setdefault(key,[0]*(idx+2))
                for j,v in enumerate(poly):
                    dest[j+add]+=v
        states=nxt
    return states.get((),[0]*(m+1))

def certificate(n,k,edges):
    check_shape(n,k,edges)
    t=int([n-2,n-1] in edges)
    a,w1,b1=local(n,k,edges,0)
    b,w2,b2=local(n,k,edges,1)
    m=len(edges)
    y=conv(w1,w2)
    if t:y=conv(y,[1,1])
    s=conv(b1,b2)+[0]*t
    p=[u-v for u,v in zip(y,s)]
    require(len(p)==m+1 and p[-1]==1 and not any(p[:n-1]) and
            all(0<=x<=comb(m,i) for i,x in enumerate(p)),"coefficient bounds")
    c=(a["Y"]*b["Y"]<<t)-a["B"]*b["B"]
    require(sum(p)==c and c*2==1<<m,"half")
    require(tree_number(n,edges)==p[n-1],"tree count")
    return dict(n=n,k=k,m=m,edges=edges,connected=c,by_size=p,t=t,left=a,right=b)

def typed_equal(a,b):
    if type(a) is not type(b):return False
    if type(a) is list:return len(a)==len(b) and all(typed_equal(x,y) for x,y in zip(a,b))
    if type(a) is dict:return set(a)==set(b) and all(typed_equal(a[k],b[k]) for k in a)
    return a==b

def original(rec):
    return {name:rec[name] for name in ("n","m","edges","connected","by_size")}

def validate(z,quick=False):
    require(type(z) is dict and {'n','k','edges'}<=set(z),"shape")
    n,k,e=z["n"],z["k"],z["edges"]
    require(typed_equal(z,certificate(n,k,e)),"certificate mismatch")
    if quick:return
    require(z["by_size"]==full_poly(n,k,e),"full graph frontier DP")
    if n<=18:
        old_verify(original(z))

def tests(z):
    for name in ("order","k","m","extra","profile","left","bool","duplicate","cross","t"):
        w=deepcopy(z)
        if name=="order":w["n"]=0
        elif name=="k":w["k"]=0
        elif name=="m":w["m"]+=1
        elif name=="extra":w["junk"]=0
        elif name=="profile":w["by_size"][w["n"]]+=1
        elif name=="left":w["left"]["Y"]+=1
        elif name=="bool":w["by_size"][-1]=True
        elif name=="duplicate":w["edges"][1]=w["edges"][0]
        elif name=="cross":w["edges"].append([0,w["k"]]);w["edges"].sort()
        elif name=="t":w["t"]^=1
        try:validate(w,quick=True)
        except (ValueError,TypeError):continue
        raise AssertionError("tamper accepted "+name)
    print("ten alterations rejected")

def twist(n,k,E):
    return sorted([u,(2*n-3-v if k<=u<n-2 and v>=n-2 else v)] for u,v in E)

def degrees(n,e):
    return sorted(sum(v in edge for edge in e) for v in range(n))

def fromlog(k):
    pair=None
    for line in sys.stdin:
        a=line.split()
        if not a:continue
        if a[0]=="pair":
            pair=(list(map(int,a[1:4])),list(map(int,a[5:8])),int(a[-1]))
        if a[0]!="hit":continue
        n,m,c=map(int,a[1:4])
        edges=sorted([int(v) for v in p.split("-")] for p in a[5:])
        z=certificate(n,k,edges)
        triple=lambda side:[z[side][i] for i in ("m","Y","B")]
        require(pair==(triple("left"),triple("right"),z["t"]),"raw block counts")
        require(m==z["m"] and c==z["connected"],"raw counts")
        yield z

def parse(path):
    def forbidden(_):raise ValueError("noninteger")
    with open(path,encoding="utf-8") as stream:
        z=json.load(stream,object_pairs_hook=unique_pairs,parse_float=forbidden,parse_constant=forbidden)
    require(type(z) is list and bool(z),"empty list")
    return z

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("file",nargs="?")
    p.add_argument("--build",type=int)
    p.add_argument("--original",action="store_true")
    p.add_argument("--test",action="store_true")
    p.add_argument("--twist",action="store_true")
    p.add_argument("--first",action="store_true")
    a=p.parse_args()
    if a.build:
        entries=[]
        for z in fromlog(a.build):
            entries.append(z)
            if a.twist:
                n,k=z["n"],z["k"]
                t=twist(n,k,z["edges"])
                if degrees(n,t)!=degrees(n,z["edges"]):
                    w=certificate(n,k,t)
                    require(w["by_size"]==z["by_size"],"twist")
                    entries.append(w)
            if a.first:break
        require(entries,"no hit")
        print(json.dumps(entries,indent=None))
    elif a.original:
        print(json.dumps([original(z) for z in parse(a.file)]))
    else:
        entries=parse(a.file)
        for z in entries:
            validate(z)
            print("n",z["n"],"m",z["m"],"c",z["connected"],"trees",z["by_size"][z["n"]-1],
                  "degrees",degrees(z["n"],z["edges"]),flush=True)
        if a.test:tests(entries[0])
