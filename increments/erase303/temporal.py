"""Finite diagnostic. No implication from an observed minimum to a limit."""
from collections import Counter
N=5000000
known=[int(z.split()[1]) for z in open('bfile') if z.strip() and z[0].isdigit()]
D=bytearray()
seen=set()
cursor={}
rows=Counter()
ordr={}
late=[]
bywidth=Counter()
fresh=Counter()
def checkpoints(n):
    now=[(k,x,p,b,r) for k,x,p,b,r in late if not any(y in seen for y in range(r,x,b))]
    print('cut',n,'new',len(late),'still_open',len(now),'first_open',now[:2],
          'stale_start_odd',sum(p for k,x,p,b,r in now),'max_current_streak',
          max((n-k for k,x,p,b,r in now),default=0))
    print('open_by_width',dict(Counter((len(str(x)),str(x)[0],p) for k,x,p,b,r in now)))
    for a in [10,100,1000,10000]:
        print('mod',a,'zero lane',len([x for k,x,p,b,r in now if x%a==0]))
for k in range(N):
    p=len(D)%2
    x=(len(D)+1)//2
    if k<4:
        def exact(m):
            a=D+str(m).encode()
            return a[::2]==a[:(len(a)+1)//2] and (len(a)%2==1 or a[len(a)//2]!=48)
        m=next(y for y in range(1,known[k]+1) if y not in seen and exact(y));w=str(m).encode()
    else:
        for t in range(1,len(D)):
            if not (p+t)%2 and D[(len(D)+t)//2]==48:continue
            fixed=bytes(D[x:x+(t+1-p)//2])
            key=p,t,fixed
            free=(t+p)//2
            u=cursor.get(key,10**(free-1) if p else 0)
            while u < 10**free:
                word=bytearray(t)
                word[p::2]=fixed
                if free:word[1-p::2]=str(u).zfill(free).encode()
                m=int(word)
                u+=1
                if m not in seen:break
            else:
                cursor[key]=u
                continue
            cursor[key]=u
            w=bytes(word)
            break
        else:raise RuntimeError(k)
    assert w[0]!=48 and m not in seen
    if k<len(known):assert m==known[k],(k,m,known[k])

    b=10**(len(w)-1)
    r=m%b
    bywidth[len(w)]+=1
    if r and not any(y in seen for y in range(r,m,b)):
        late.append((k+1,m,p,b,r))
        fresh[len(w),p]+=1
    D.extend(w);seen.add(m);ordr[m]=k+1
    if k+1 in [1000,10000,100000,500000,1000000,2000000,3000000,4000000,N]:checkpoints(k+1)
assert D[::2]==D[:(len(D)+1)//2]
print('widths',sorted(bywidth.items()),'new_by_phase',sorted(fresh.items()))
print('largest lags, resolved only',
      sorted(((min(ordr.get(y,N+1) for y in range(r,x,b))-k,k,x,p) for k,x,p,b,r in late
               if any(y in seen for y in range(r,x,b))),reverse=True)[:7])
print('first',late[:10])
print('digits',len(D),'distinct',len(seen),'OEIS checks',len(known),'mex',next(x for x in range(1,N) if x not in seen))

print('arrival records by width, start phase, first digit, units',sorted(Counter((len(str(x)),p,str(x)[0],x%10) for i,x,p,b,r in late).items()))
print('nonzero examples',[(i,x,p) for i,x,p,b,r in late if x%10][-10:])
print('non-one examples',[(i,x,p) for i,x,p,b,r in late if x//b!=1][-10:])
print('positive units at odd ends',[(i,x,p) for i,x,p,b,r in late if x%10 and (len(str(x))+p)%2][-10:])
def measure(v):
    v=sorted(v)
    if not v:return (0,0,0)
    left=right=last=start=v[0]
    for z in v[1:]:
        if z!=last+1:start=z
        if z-start>right-left:left,right=start,z
        last=z
    return right-left+1,left,right
print('longest consecutive arrival record run',measure(x for k,x,p,b,r in late))
print('longest consecutive outstanding run',measure(x for k,x,p,b,r in late if not any(y in seen for y in range(r,x,b))))
