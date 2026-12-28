"""Reject a one-unit upward error at a root-cone lower endpoint."""
from replay_parent import vals,need,Q,R,cap,Path,hi
from replay_154 import bare,predecessor
from functools import cache

def case(tag,b,g):
    raw=Path('proof/'+tag+'.cert').read_bytes()
    todo=[(0,R,0,Q)];selected=None;checked=0;strict=0
    for j,(op,t,x,y) in enumerate(vals(raw)):
        l,h,m,n=todo.pop()
        if op==-1:todo.extend(((t,h,m,n),(l,t,m,n)))
        elif op==-2:todo.extend(((l,h,t,n),(l,h,m,t)))
        elif op==3:
            den=3*g(h)
            q,rem=divmod(Q*Q,den)
            need(t==0 and x==max(m,q) and y==min(n,hi(l)),'floor of retained ratio')
            if rem and x==q and x>m:
                need(x*den<Q*Q<(x+1)*den,'strict rounding witness')
                strict+=1;selected=(j,den,x)
            checked+=1
    need(not todo and checked>0 and selected,'floor witness')
    j,den,x=selected
    lines=raw.splitlines(True)
    z=lines[j].split()
    z[2]=str(x+1).encode()
    lines[j]=b' '.join(z)+b'\n'
    try:predecessor(b''.join(lines),b,g)
    except ValueError as er:need('endpoint retention' in str(er),'wrong rejection')
    else:raise ValueError('upward shift was accepted')
    print('PASS floor',tag,'retained',checked,'nonintegral active bounds',strict,
          'line',j+1,'strict bounds',x*den,Q**2,(x+1)*den,'REJECT +1',flush=True)

def run():
    case('pre154',bare(1),bare(5))
    case('outer0054',bare(0),bare(6))
    # The transferred support is zero on the root axis because all retained angles are acute.
    v=predecessor(Path('proof/outer0054.cert').read_bytes(),bare(0),bare(6))
    need(max(h for h,r in v)<R,'first-link angles')
    @cache
    def transfer(t):
        return max([cap(0,t)]+[-(-cap(0,t+h)*Q//r) for h,r in v])
    case('mid0054',transfer,bare(5))
if __name__=='__main__':run()
