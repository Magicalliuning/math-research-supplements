"""Return an upper bound for 12 times the negative tail moment per unit
section area, multiplied by (1+c)^2. All four depths use scale Q."""
from replay_banks import *
def poly(a,b,d):
    return (Q+a)*(Q+b)*(Q+d)*(a+b+d-Q)
def price(a,b,d,c):
    need(a>=b>=d and c>=0,'ordered face depths and nonnegative slice')
    if c>=a:return 0
    baseline=poly(c,c,c)
    if c>=b:return poly(a,c,c)-baseline
    if c<=d:return poly(a,b,d)-baseline
    x=(b-c)*(c-d)*(Q+a)
    y=(a-c)*(b-d)*(Q+c)
    high=poly(a,b,c)
    low=poly(b,c,c)
    need(x>0 and y>0 and high>=low>=baseline,'face cross ratio and ordering')
    return high-baseline-(x*(high-low)//(x+y))

def comparison(a,b,c,weights):
    # Each component except a lower bound on Y is monotone increasing.
    x=a[0]+b[0]
    y=a[1]+b[1]
    f=up(BASE*x*x,x*x+y*y) if y else BASE
    u,v,w=sorted(a[2:5]+b[2:5],reverse=True)[:3]
    T=price(u,v,w,c)
    out=up(T*f,Q**4)
    j=5
    for scale in weights:
        X,Y,Z=a[j]+b[j],a[j+1]+b[j+1],a[j+2]+b[j+2]
        L=X*X+Z*Z
        out+=up(scale*L,L+Y*Y)
        j+=3
    return out
def check_products(L,R,c,weights):
    A,B=ProductNode(L,weights),ProductNode(R,weights)
    todo=[(A,B)]
    maximum=number=covered=0
    while todo:
        u,v=todo.pop()
        m=comparison(u.top,v.top,c,weights)
        if m<BASE:
            covered+=u.size*v.size
            maximum=max(m,maximum);number+=1
            continue
        need(u.span or v.span,('pair cost',m,u.top,v.top))
        if u.span>=v.span:
            for item in u.children:todo.append((item,v))
        else:
            for item in v.children:todo.append((u,item))
    need(covered==len(L)*len(R),'uncovered terminal profile')
    return covered,number,maximum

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
            for row in law.profile(box):out.append(upper_shape(replace_rank(row,special),0))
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
            need(method=='two_vertex_tail','comparison type')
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

