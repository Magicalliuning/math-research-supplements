"""Cover the whole angular interval for every predecessor transverse bound."""
from replay_tri import Q,lo,hi,need,band_profile,BANDS,R,N,cap
def audit():
    n=0
    for w in sorted({g for l,h,g in BANDS}|{82,110}):
        arms=[band_profile(k,w) for k in range(3)]
        for i in range(N+1):
            radius=185*Q//100
            # In the rear hemisphere, f(t)=w sin t-185 cos t has f''=-f<=0.
            # Either f is increasing up to the right endpoint, or the
            # independent norm bound alone is already included in the table.
            rising=i<=R or w*lo(i)+185*lo(R-i)>=0
            point=w*hi(R-i)-(100 if i<=R else 185)*lo(i)
            for k,table in enumerate(arms):
                h=table(i)
                need(h>=cap(k,i) and (not i or table(i-1)<=h),'prefix majorant')
                need(h>=radius or rising and 100*h>=point,'interior between two ticks')
                n+=1
    print('PASS support between angular grid points',n,'majorants')
if __name__=='__main__':audit()
