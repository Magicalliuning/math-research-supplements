"""Independent integer verifier for turn sheets with restricted opposite arm
and a single possible off-axis child at level three. No search engine imports."""
from replay_geo56 import *

# R and D are the root and the unit third mark. For a unit n the parameters
# lambda and mu below multiply R.V >= 2 |V|^2 - |V| and D.V >= r.
@lru_cache(500000)
def sibling(r,cosine,c,d,prelimit):
    if not r:return prelimit
    best=prelimit
    # denominator 8 for the two multipliers
    for a in (3,4,5,6,7,8,10,12,16):
        for b in (1,2,3,4,6,8,10,12,16):
            z=(64+a*a+b*b)*Q*Q+(2*a*b*cosine-16*a*c-16*b*d)*Q
            need(z>=0,'norm of residual')
            t=(8+a)*Q+ceilsqrt(z)
            v=up(t*t,8*a*Q) if t<=4*a*Q else t-2*a*Q
            best=min(best,up(v-b*r,16))
    return max(best,0)

def central_depth(ctrl,lands,basis,z):
    # n_z has + sign in arm 1, - sign in arm 0 throughout this function.
    c=mul(cs(basis[2],basis[2]),cs(z,z))[0]
    delta=inv(c,True)
    early=cap(2,delta)
    if ctrl[0]==2:return early,early
    raw=cap(3,delta)
    result=early
    for i,arm in enumerate(lands):
        for l,h,t,_ in arm:
            if result>=raw:return early,raw
            q=tri_lower(h)*t//Q
            d=projection(l,h,(2*i-1)*z,basis)
            result=max(result,sibling(q,hi(l),c,d,raw))
    return early,min(result,raw)

def restrict_ledger(law,ctrl,lands,i):
    basis=law.bend
    k=3-i
    revised=[]
    for z,d,m,pad,common in law.axes:
        _,center=central_depth(ctrl,lands,basis,(2*i-1)*z)
        wing=max(up(upper*growth(a,b,-z,basis,k),Q) for a,b,_,upper in lands[1-i])
        revised.append((z,d,m,pad,min(common,max(center,wing))))
    law.axes=revised
    a,b=central_depth(ctrl,lands,basis,(2*i-1)*law.t)
    first=up(Q*a,law.axis)
    last=up(Q*b,law.axis)
    need(first<=last<=law.core,'early ranks')
    law.core=first
    return last if i==0 else first

def replace_rank(row,r):
    return row[:2]+tuple(sorted((*row[2:5],r),reverse=True)[:3])+row[5:]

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
        special=restrict_ledger(law,ctrl,land,i)
        out=[]
        for box in tiles:
            for row in law.profile(box):out.append(upper_shape(replace_rank(row,special),c))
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
            need(method=='bank_moments','comparison type')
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

