"""Scope and regression tests of a centered five-plus-six certificate."""
from replay_balance import *
from replay_region import targets
THEOREMS={
 'phaseBc':([(65*D,115*D,8600000,Q)]*2,(500000,850000,3,7,3750000,2,3,48,6,3,0,0)),
 'phase1':([(78*D,100*D,9400000,Q)]*2,(0,500000,0,7,3800000,2,3,48,6,3,0,0)),
}
def confirm(tag):
    expected=THEOREMS[tag]
    p=Path('proof/balance_'+tag+'.json')
    digest,domains,params,data,boxes=load_file(p)
    need((domains,params)==expected,'linked claim')
    a,b=domains
    x,y,g,t,c,h,j,n,ng,core,E,F=params
    need((core,E,F)==(3,0,0),'core-only theorem')
    names=[int(r.split()[0]) for r in targets() if r.split()[1]=='core']
    need(names==[5520,5521,5533,5587,9214] and len(set(names))==5,'height-six tree identifiers')
    reg,weights=grid(c,n,h)
    L=boxes[0]
    sample=Ledger((x,y,g*D),-t*D,2,E,core,j,c,n,h,ng,data)
    r=sample.profile(L[0])
    first=upper_shape(r[0],c)
    num=len(r)
    badrecord=tuple([SCALE,0,Q,Q,Q]+[n for _ in weights for n in (SCALE,0,0)])
    tests=[
      ('uncovered last rectangle',lambda:verify_tiling(a,L[:-1])),
      ('overlap',lambda:verify_tiling(a,L+L[:1])),
      ('upper angle',lambda:verify_tiling(a,L+[(a[0],N,0,Q)])),
      ('zero-width box',lambda:verify_tiling(b,[(b[0],b[0],b[2],b[3])])),
      ('bad moment order',lambda:upper_shape((1,1,0,Q,0,*first[5:]),c)),
      ('negative width factor',lambda:upper_shape((1,-1,*first[2:]),c)),
      ('false product',lambda:check_products([badrecord],[badrecord],c,weights)),
      ('negative multiplier',lambda:Ledger((x,y,g*D),-t*D,2,E,core,j,c,n,h,ng,[(1,-1)]+data[1:])),
      ('missing last multiplier',lambda:Ledger((x,y,g*D),-t*D,2,E,core,j,c,n,h,ng,data[:-1])),
      ('noninteger',lambda:integer_array([True],1))]
    for name,fn in tests:
        try:fn()
        except ValueError:print('REJECT',name)
        else:raise RuntimeError(name)
    print('PASS two-arm scope',tag,digest,'core',names,'angle ticks and normalized ratio',domains,'bend w',x,y,'gates sampled',num,'mutations',len(tests))
if __name__=='__main__':
    for tag in sys.argv[1:]:confirm(tag)

