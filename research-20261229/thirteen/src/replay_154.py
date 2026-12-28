"""Reduction of the root-side leaf to the extended five-level support envelope."""
from replay_rotor import *
from replay_parent import vals
def predecessor(raw,H,G):
    todo=[(0,R,0,Q)];out=[];hist=Counter()
    for op,t,a,b in vals(raw):
        need(todo,'trailing instruction')
        l,h,m,p=todo.pop()
        x=m;y=min(p,hi(l))
        if 3*H(0)<Q:x=max(x,Q**2//(3*G(h)) if G(h)>0 else Q+1)
        if 3*G(0)<Q:y=min(y,3*H(h))
        hist[op]+=1
        if op==-1:
            need(l<t<h and a==b==0,'predecessor angle')
            todo.extend(((t,h,m,p),(l,t,m,p)))
        elif op==-2:
            need(m<t<p and a==b==0,'predecessor norm')
            todo.extend(((l,h,t,p),(l,h,m,t)))
        elif op==0:need((x>y or y<=0 or (3*H(0)<Q and 3*G(h)*y<Q*Q)) and t==a==b==0,'empty link')
        elif op==3:
            need((t,a,b)==(0,x,y) and 0<x<=y,'endpoint retention')
            out.append((h,x))
        else:
            need(op in (1,2) and (op==1 or x>0),'direction')
            def S(z):
                v=min(N,max(abs(l-z),abs(h-z)))
                if op==1:return max(H(abs(z)),up(G(v)*y,Q))
                return max(G(abs(z)),up(H(v)*Q,x))
            check_axis(l,h,x if op==1 else Q**2//y,t,a,b,S)
    need(out and not todo,'unfinished precursor')
    print('PASS precursor partition',dict(hist),'retained',len(out),flush=True)
    return out
@cache
def safe(g):
    c=lo(g);s=hi(R-g)
    ans=(Q+c)//2
    if c>=0:
        v=2*Q**2//(3*max(1,s))
        d=39*s-25*c
        if d>0:v=min(v,39*Q**2//(2*d))
        ans=max(ans,min(5*Q,v))
    return ans
def bracket():
    bounds=predecessor(Path('proof/pre154.cert').read_bytes(),bare(1),bare(5))
    need(all(3*hi(R-u)<=2*r and u<R for u,r in bounds),'root cylinder')
    high=max(u for u,r in bounds)
    floors=[min(v for w,v in bounds if w>=j) for j in range(high+1)]
    def reduce(box):
        x,y,s,r,h=box
        f=max(r[0],floors[x[0]])
        g=min(r[1],hi(x[0]))
        z=Shape(box[:3],()).U[1]
        w=min(h[1],hi(y[0]));a=safe(z)
        if g<f or w<h[0] or w*Q<=f*a:return None
        return box[:3]+((f,g),(max(h[0],a*f//Q),w))
    return ((0,high),(0,R),(-W,W),(0,Q),(0,Q)),reduce
def read154(rows,plan,reader=Rotor):
    root,restrict=bracket()
    left=[root];volume=0;hist=Counter()
    for j,row in enumerate(rows,1):
        need(left,'extra certificate data')
        box=left.pop()
        try:
            op,*args=row.decode('ascii').split()
            v=list(map(int,args))
            need(row==(' '.join([op]+list(map(str,v)))+'\n').encode(),'syntax')
            if op=='S':
                i,x=v
                need(0<=i<len(box) and box[i][0]<x<box[i][1],'split bounds')
                l,h=box[i]
                left.extend(box[:i]+(p,)+box[i+1:] for p in ((x,h),(l,x)))
            else:
                work=restrict(box)
                if work is None:need(op=='K' and not v,'retention syntax')
                else:
                    need(op=='C','uncovered region')
                    reader(work,plan).leaf(work,plan[1],plan[2],v)
                volume+=prod(b-a for a,b in box)
            hist[op]+=1
        except Exception as e:raise ValueError((j,box,row[:140],str(e))) from e
    need(not left and volume==prod(h-l for l,h in root),'incomplete 154')
    print('PASS 154',dict(hist),'volume',volume,flush=True)
if __name__=='__main__':
    plan=((bare(5),bare(0),bare(0)),(1,1),0,(-1,-1),False)
    with open('proof/side154.cert','rb') as f:read154(f,plan)
