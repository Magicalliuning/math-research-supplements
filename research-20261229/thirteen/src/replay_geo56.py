"""Read a union of two-arm product covers without any search module."""
from replay_balance import *
from itertools import product
UNIT=(0,N,0,Q)
def corners(tiles):
    events=Counter()
    for x,z,a,b in tiles:
        need(0<=x<z<=N and 0<=a<b<=Q,'positive rectangle inside the angle/length domain')
        events[x,a]+=1;events[z,b]+=1;events[x,b]-=1;events[z,a]-=1
    return {k:v for k,v in events.items() if v}
def partition(tiles,land):
    need(land and tiles and corners(tiles)==corners(land),'not the prescribed subset of rectangles')
def masks(n,m):
    need(isinstance(m,int) and 0<m<1<<n,'group selection')
    return [i for i in range(n) if m>>i&1]
def scope_groups(groups):
    need(1<=len(groups)<=30 and all(groups),'groups of arm rectangles')
    banks=[[integer_array(row,4) for row in group] for group in groups]
    verify_tiling(UNIT,[r for v in banks for r in v])
    return banks
def rankcheck(bend,t,ctrl,lands):
    A=lo(bend[2])*lo(t)//Q
    need(A>0 and abs(t)<=55*D,'rank axis')
    def depth(v):return up(v*Q,A)
    # All points in the first two levels, plus the optional single
    # central leaf. This envelope overcounts actual multiplicities.
    center=depth(cap(2,inv(A,True)))
    pool=[center]*3+[depth(cap(ctrl[0],inv(A,True)))]
    for i,part in enumerate(lands):
        k=2+i;tag=ctrl[i+1]
        peaks=[0]*3
        for a,b,l,v in part:
            seq=[depth(up(v*growth(a,b,(2*i-1)*t,bend,j),Q)) for j in range(k+1)]
            if tag:seq.append(seq[k-1 if tag==1 else k])
            for j,r in enumerate(sorted(seq,reverse=True)[:3]):peaks[j]=max(peaks[j],r)
        pool+=peaks
    score=sum(sorted(pool,reverse=True)[:3])
    need(score<Q,'top-three must be strictly subcritical')
    return score
def replay_pair(obj,basis,ctrl,land):
    need(set(obj)=={'axis','controls','left','right'},'moment pair fields')
    g,t,c,h,j,n,ng=integer_array(obj['axis'],7)
    basis=(*basis,g*D)
    params=[integer_array(u,2) for u in obj['controls']]
    sides=[]
    for i,key in enumerate(('left','right')):
        tiles=[integer_array(row,4) for row in obj[key]]
        partition(tiles,land[i])
        law=Ledger(basis,(2*i-1)*t*D,2+i,ctrl[1+i],ctrl[0],j,c,n,h,ng,params)
        out=[]
        for box in tiles:
            for row in law.profile(box):out.append(upper_shape(row,c))
        sides.append(out)
        print('arm',i,'rectangles',len(tiles),'profiles',len(out),flush=True)
    return check_products(*sides,c,law.weights)
def replay_sheet(obj,ctrl):
    need(set(obj)=={'turn','banks','entries'},'sheet fields')
    basis=integer_array(obj['turn'],2)
    need(0<=basis[0]<basis[1]<=Q,'turn interval')
    U,V=map(scope_groups,obj['banks'])
    need(len(obj['banks'])==2,'pair of domains')
    labels=set(product(range(len(U)),range(len(V))))
    print('turn',basis,'groups',len(U),len(V),flush=True)
    counts=Counter()
    for item in obj['entries']:
        need(set(item)=={'sets','method','body'},'entry fields')
        l,r=integer_array(item['sets'],2)
        L=masks(len(U),l);H=masks(len(V),r)
        sub=set(product(L,H))
        need(sub<=labels,'repeated rectangle product')
        labels-=sub
        lands=[[z for i in v for z in u[i]] for u,v in [(U,L),(V,H)]]
        print('check domains',l,r,'pieces',*map(len,lands),flush=True)
        method=item['method']
        if method=='ranks':
            g,t=integer_array(item['body'],2)
            need(0<=g<=60 and abs(t)<=55,'tilt')
            val=rankcheck((*basis,g*D),t*D,ctrl,lands)
            print('PASS rank sum',val,flush=True)
        else:
            need(method=='moments','comparison type')
            amount,n,v=replay_pair(item['body'],basis,ctrl,lands)
            counts['terminal pairs']+=amount;counts['monotone groups']+=n
            print('PASS moment pair',amount,n,v,flush=True)
        counts[method]+=len(sub)
    need(not labels,'missing region of the two-arm product')
    return basis,counts
def check_file(path):
    start=monotonic_ns()
    raw=Path(path).read_bytes()
    q=json.loads(raw,parse_float=impossible,parse_constant=impossible)
    need(raw==json.dumps(q,sort_keys=True,separators=(',',':')).encode()+b'\n','canonical profile')
    need(set(q)=={'model','sheets','range'},'certificate fields')
    a,b=integer_array(q['range'],2)
    ctrl=integer_array(q['model'],3)
    need(ctrl[0] in (2,3) and all(u in (0,1,2) for u in ctrl[1:]),'type of central extra')
    print('loaded',path,sha256(raw).hexdigest(),ctrl,a,b,flush=True)
    x=a;counts=Counter()
    for part in q['sheets']:
        (l,r),tally=replay_sheet(part,ctrl)
        need(l==x,'incomplete turn coverage')
        x=r;counts.update(tally)
    need(a<x==b,'turn range')
    print('PASS full angular product',ctrl,a,b,'of',Q,dict(counts),'ms',(monotonic_ns()-start)//1000000,flush=True)
    return ctrl,a,b
if __name__=='__main__':
    for p in sys.argv[1:]:check_file(p)

