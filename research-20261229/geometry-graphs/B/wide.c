/* Grouped ternary transform for terminal attachment profiles. 
   For a local vertex the split state is empty, left or right, so process
   three coefficients into four values for the two attachment bits.
   The wired count needs only the ternary sum of the two bitmasks.
   Search is heuristic; every hit must be rechecked from the edge list. */
extern int printf(const char *, ...);
extern int fflush(void *);
extern void *calloc(unsigned long, unsigned long);
extern unsigned long long strtoull(const char *, char **, int);
extern long clock(void);
typedef unsigned int I;
typedef unsigned long long U;
typedef unsigned __int128 Q;
_Static_assert(sizeof(U)==8 && sizeof(I)==4,"word size");
#define MAXK 13
#define LIMIT 600000u
#define TRITS 1594323u
#define LO 7u
#define LS (1u<<(2*LO))
#define HS (1u<<(2*(MAXK-LO)))
#define TS 2187u
#define N (1u<<MAXK)
typedef struct {
    U bits;
    I y,b,info,next;
} Entry;
typedef struct {
    I k,mini,maxi,mind,minm,maxm;
} Limits;
static Limits left,right,lim;
static Entry *table;
typedef struct {I head, mask;} Bucket;
static Bucket *heads;
static I capacity,used,hashbits,hashmask,lowbits,L,capL,capR, minY, maxY;
static I collect,stop,hits,goal,adj[MAXK],degree[MAXK],pop[N];
static U graphs,seen,eligible,probes,matched,dedup,passed;
static U residuals[64],seed;
static I best=65;
static U best_mask=0, minerr=~(U)0;
static I useful(U a,U b) {
    if(!(a%3) && !(b%3))return 0;
    if(!(a%5) && !(b%5))return 0;
    if(!(a%7) && !(b%7))return 0;
    if(!(a%11) && !(b%11))return 0;
    if(!(a%13) && !(b%13))return 0;
    return 1;
}
static I limit1,limit2,method;
static I es[N];
static U h[N],h2[N],wired[TRITS],coeff[HS*TS],work[LS];
static Q bases[LIMIT+1];
static I pw3[MAXK+1],trit[N],xpos[LS],zpos[LS],tpos[LS],sz[LS];

static I inverse(I u) {
    /* Newton iteration in the unsigned ring, starting correct modulo 2. */
    I v=1;
    for(I i=0;i<5;i++) v*=2u-u*v;
    return v;
}
static void writepart(Q code,I k,I off) {
    I x=left.k+right.k, a=0;
    for(I i=0;i<k;i++) for(I j=i+1;j<k;j++,a++)
        if((code>>a)&1u) printf(" %u-%u",off+i,off+j);
    for(I t=0;t<2;t++) for(I i=0;i<k;i++,a++)
        if((code>>a)&1u) printf(" %u-%u",off+i,x+t);
}
static void printpow(I k){
    I digits[48]={1},n=1;
    for(I z=0;z<k;z++){
        I carry=0;
        for(I i=0;i<n;i++){
            I w=2*digits[i]+carry;digits[i]=w%10;carry=w/10;
        }
        if(carry)digits[n++]=carry;
    }
    while(n)printf("%u",digits[--n]);
}
/* In each bucket the common low bits of both odd ratios are implicit.
   The upper residue and the displacement s have at most 12+6 bits. */
typedef struct { U y,b; Q bits; I m,index,mask,tag; } Request;
static Request req[128];
static I fill;
static I flagbit(I tag) {
    return 1u<<((tag*0x9e3779b9u)>>27);
}
static I norm31(U x,I m) {
    return (I)(m>31 ? x>>(m-31) : x<<(31-m));
}
static void insert_request(const Request *r) {
    Bucket *h0=heads+r->index;
    I y=norm31(r->y,r->m),b=norm31(r->b,r->m);
    if(h0->mask & r->mask){
        for(I q=h0->head;q;q=table[q].next){
            Entry p=table[q];
            if(p.y==y && p.b==b) {dedup++;return;}
        }
    }
    if(used==capacity){stop=2;return;}
    I info=r->tag;
    table[++used]=(Entry){(U)r->bits,y,b,info,h0->head};
    h0->head=used;
    h0->mask|=r->mask;
}
static void match_request(const Request *r) {
    Bucket p0=heads[r->index];
    if(!(p0.mask & r->mask))return;
    for(I q=p0.head;q;q=table[q].next){
        probes++;
        Entry p=table[q];
        I tag=p.info;
        I t=(tag-r->tag)&63;
        if(t>1 || (tag>>6)!=(r->tag>>6))continue;
        matched++;
        Q c=((Q)r->y*p.y<<t)-(Q)r->b*p.b;
        const Q want=(Q)1<<(30+r->m+t);
        if(c!=want) {
            I v=__builtin_ctz(p.y)+__builtin_ctzll(r->y)+t;
            Q width=(Q)1<<(v+2*L+1);
            Q diff=c<want ? want-c : c-want;
            if(diff&(width-1)){printf("invalid bucket\n");stop=3;return;}
            U quotient=(U)(diff/width);
            I lg=quotient ? 64-__builtin_clzll(quotient) : 0;
            if(lg<64) residuals[lg]++;
            if(quotient<minerr)minerr=quotient;
            if(lg<best){best=lg;best_mask=(U)r->bits;}
            continue;
        }
        I off=(left.k*(left.k-1))/2;
        Q full=bases[p.bits>>26]|((Q)(p.bits&0x3ffffffu)<<off);
        I mp=__builtin_popcountll((U)full)+__builtin_popcountll((U)(full>>64));
        I mfull=mp+r->m+t;
        U y=mp>31 ? (U)p.y<<(mp-31) : (U)p.y>>(31-mp);
        U b=mp>31 ? (U)p.b<<(mp-31) : (U)p.b>>(31-mp);
        printf("pair %u %llu %llu / %u %llu %llu t %u\n",mp,y,b,r->m,r->y,r->b,t);
        printf("hit %u %u ",left.k+right.k+2,mfull);
        printpow(mfull-1);printf(" %llu",graphs);
        writepart(full,left.k,0);writepart(r->bits,right.k,left.k);
        if(t) printf(" %u-%u",left.k+right.k,left.k+right.k+1);
        printf("\n");fflush((void*)0);
        if(++hits>=goal){stop=1;return;}
    }
}
static void flush_batch(void){
    for(I j=0;j<fill && !stop;j++){
        if(j+16<fill){
            Request *t=req+j+16;
            Bucket p=heads[t->index];
            if(p.mask&t->mask)__builtin_prefetch(table+p.head,0,1);
        }
        if(collect)insert_request(req+j);
        else match_request(req+j);
    }
    fill=0;
}
static inline void schedule(U y,U b,I m,Q bits,int s,I sig){
    I base=(sig&lowbits)>>1,index=base&hashmask;
    I tag=((base>>hashbits)<<6)|((I)(collect?s:-s)&63u);
    I mask=flagbit(tag);
    if(!collect)mask|=flagbit((tag&~63u)|((tag+1)&63u));
    __builtin_prefetch(heads+index,0,1);
    req[fill++]=(Request){y,b,bits,m,index,mask,tag};
    if(fill==128)flush_batch();
}
/* Blocks store the remaining low ternary digits, then four-way
   outcomes for processed coordinates. Expand groups backwards in place. */
static void expand4(U *a,I digits,I stride){
    for(I t=0;t<digits;t++,stride*=4){
        for(I j=pw3[digits-t-1];j-->0;){
            U *from=a+3*j*stride,*to=a+4*j*stride;
            for(I v=0;v<stride;v++){
                U b=from[stride+v],c=from[2*stride+v];
                U r=from[v]+b+c;
                to[v]=r;to[stride+v]=r+b;to[2*stride+v]=r+c;to[3*stride+v]=r+b+c;
            }
        }
    }
}
static void expand3(U *a,I digits){
    I stride=1;
    for(I t=0;t<digits;t++,stride*=3){
        for(I j=1u<<(digits-t-1);j-->0;){
            U *from=a+2*j*stride,*to=a+3*j*stride;
            for(I v=0;v<stride;v++){
                U b=from[stride+v],r=from[v]+b;
                to[v]=r;to[stride+v]=r+b;to[2*stride+v]=r+3*b;
            }
        }
    }
}
#ifdef CHECK_TRANSFORM
static void cross(I k, I x, I z, U y, U b) {
    I n=1u<<k,v=n-1;
    U wy=0,wb=0;
    for(I a=0;a<n;a++){
        I t=v^a;
        wy+=h[t]<<(es[a]+pop[x&a]+pop[z&a]);
        for(I j=t;;j=(j-1)&t){
            wb+=h2[t^j]<<(es[a]+es[j]+pop[x&a]+pop[z&j]);
            if(!j)break;
        }
    }
    if(wy!=y||wb!=b){printf("TRANSFORM ERROR %u %u %llu %llu %llu %llu\n",x,z,wy,y,wb,b);stop=3;}
}
#endif

/* For each half, group binary attachment pairs by their ternary profile.
   All members of a group have the same number of attachments. */
static I sizes[TS],codes[LS],starts[TS+1],allowed[LS],powerY[TS],raw_height[TS];
static void init_codes(I digits){
    I max=1u<<(2*digits),q=pw3[digits];
    for(I j=0;j<q;j++)sizes[j]=0;
    for(I i=0;i<max;i++)sizes[tpos[i]]++;
    starts[0]=0;
    for(I j=0;j<q;j++){starts[j+1]=starts[j]+sizes[j];sizes[j]=0;}
    for(I i=0;i<max;i++){I j=tpos[i];codes[starts[j]+sizes[j]++]=i;}
    for(I j=0;j<q;j++)sizes[j]=sz[codes[starts[j]]];
}
static I hstarts[TS+1],hcodes[LS],hsizes[TS];
static void prepare_groups(I k){
    init_codes(k>LO?k-LO:0);
    __builtin_memcpy(hstarts,starts,sizeof(starts));
    __builtin_memcpy(hsizes,sizes,sizeof(sizes));
    __builtin_memcpy(hcodes,codes,sizeof(codes));
    init_codes(k<LO?k:LO);
}
static U requested,avoided,base_reps;
static long budget;
static I timed_out;

extern int open(const char *,int,...);
extern long read(int,void *,unsigned long);
extern int close(int);
static U memfree(void) {
    char buf[4096];int fd=open("/proc/meminfo",0);
    if(fd<0)return 0;
    long n=read(fd,buf,4095);close(fd);
    if(n<=0)return 0;
    buf[n]=0;
    for(long i=0;i+13<n;i++)
        if(!__builtin_memcmp(buf+i,"MemAvailable:",13))return strtoull(buf+i+13,0,10);
    return 0;
}
static void evaluate_masks(I k,I edges,I pos,Q init) {
    I l=k<LO?k:LO,hi=k-l,low=1u<<(2*l),span=pw3[l],cap=collect?capL:capR;
    expand4(coeff,hi,span);
    for(I j=0;j<pw3[hi];j++){
        I count=0,y0=j*span,m0=edges+hsizes[j];
        if(m0>lim.maxm||m0+2*l<lim.minm)continue;
        for(I t=0;t<span;t++){
            I m=m0+sizes[t];
            if(m<lim.minm||m>lim.maxm)continue;
            U y=wired[y0+t];
            if(y<((U)minY<<(m-10))||y>((U)maxY<<(m-10)))continue;
            if(y<=(1ull<<(m-1))||y>=(1ull<<m))continue;
            I a=__builtin_ctzll(y);
            if(m<1+a+L||m>cap+a)continue;
            powerY[t]=a;
            raw_height[t]=m>cap?(1u<<(m-cap))-1:0;
            for(I v=starts[t];v<starts[t+1];v++)allowed[count++]=codes[v];
        }
        if(!count){avoided++;continue;}
        for(I zidx=hstarts[j];zidx<hstarts[j+1];zidx++){
            I u=hcodes[zidx];
            if(xpos[u]<zpos[u])continue;
            requested++;
            I x0=xpos[u]<<l,z0=zpos[u]<<l;
            __builtin_memcpy(work,coeff+u*span,span*sizeof(U));
            expand4(work,l,1);
            for(I p=0;p<count;p++){
                I i=allowed[p],t=tpos[i];
                U b=work[i];
                if((b&raw_height[t])||!b)continue;
                I x=x0+xpos[i],z=z0+zpos[i];
                if(!z||x<z)continue;
                seen++;
                I m=m0+sz[i];
                U y=wired[y0+t];
#ifdef CHECK_TRANSFORM
                if(k<=7||((seen*2654435769u)&0x7fffu)==1u)cross(k,x,z,y,b);
                if(stop)return;
#endif
                if(b>=y)continue;
                eligible++;
                if(!useful(y,b))continue;
                I a1=powerY[t],a2=__builtin_ctzll(b);
                int s=(int)a2-(int)a1;
                if(s<-7||s>8)continue;
                /* Exclude profiles with most of their mass on a split. */
                if(b*1024u>(U)410u*y)continue;
                passed++;
                I A=(I)(y>>a1),D=(I)(b>>a2);
                I sig=collect?A*inverse(D):D*inverse(A);
                Q code=collect?(graphs<<26)|x|(z<<k):init|((Q)x<<pos)|((Q)z<<(pos+k));
                schedule(y,b,m,code,s,sig);
                if(stop)return;
            }
        }
    }
    (void)low;
    flush_batch();
}

static void report(void) {
    printf("%s graphs %llu pairs %llu kept %llu uniqueLeft %u duplicates %llu probes %llu keys %llu hits %u admitted %llu cpu_us %ld\n",
        collect?"store":"match",graphs,seen,eligible,used,dedup,probes,matched,hits,passed,clock());
    fflush((void*)0);
}
static void basegraph(I edges) {
    if(budget>0 && clock()>=budget){
        printf("sample budget complete at %llu graphs, collection phase %u\n",graphs,collect);
        timed_out=1;stop=1;return;
    }
    if((graphs&15u)==0u) {
        U freeKiB=memfree();
        if(freeKiB<17825792ull){printf("memory reserve stop %llu KiB\n",freeKiB);stop=4;return;}
        if(!(graphs&1023u)){printf("monitor graph %llu availableKiB %llu skipped %llu expanded %llu pruned %llu\n",
          graphs,freeKiB,base_reps,requested,avoided);fflush((void*)0);}
    }
    const I k=lim.k,n=1u<<k,v=n-1;
    Q init=0;
    I pos=0;
    graphs++;
    if(graphs==1||!(graphs%(k>=13?32:k>=10?64:256))) report();
    for(I i=0;i<k;i++) for(I j=i+1;j<k;j++,pos++)
        init|=(Q)((adj[i]>>j)&1u)<<pos;
    h[0]=1;
    for(I a=1;a<n;a++){
        I t=a&(a-1);
        es[a]=es[t]+pop[t&adj[__builtin_ctz(a)]];
        U z=0;
        for(I b=a;b;b=(b-1)&a) z-=h[a^b]<<es[b];
        h[a]=z;
    }
    for(I a=0;a<n;a++){
        U z=0;
        for(I b=a;;b=(b-1)&a){
            z+=h[b]*h[a^b];
            if(!b)break;
        }
        h2[a]=z;
        wired[a]=h[v^a]<<es[a];
    }
    if(collect){
        if(graphs>LIMIT){stop=3;return;}
        bases[graphs]=init;
    }
    expand3(wired,k);
    for(I a=0;a<n;a++){
        I t=v^a;
        for(I b=t;;b=(b-1)&t){
            coeff[trit[a]+2*trit[b]]=h2[t^b]<<(es[a]+es[b]);
            if(!b)break;
        }
    }
    evaluate_masks(k,edges,pos,init);
}
/* Sort degrees down. Keep a representative locally maximal under
   each exchange of two vertices of equal degree. See CLASSIFY4.md. */
static void enumerate(I i,I edges) {
    if(edges>lim.maxi||stop)return;
    I k=lim.k,rest=k-i;
    if(edges+rest*(rest-1)/2<lim.mini)return;
    if(!rest) {basegraph(edges);return;}
    I top=i?degree[i-1]:k-1,partial=pop[adj[i]];
    if(partial>top||partial+rest-1<lim.mind)return;
    I hi=(1u<<k)-(1u<<(i+1));
    for(I bits=hi;;bits=(bits-1)&hi){
        I d=partial+pop[bits];
        if(d>=lim.mind&&d<=top){
            I cur=adj[i]|bits,ok=1;
            for(I j=i;j>0&&degree[j-1]==d;j--){
                I mask=(adj[j-1]^cur)&~((1u<<(j-1))|(1u<<i));
                if(mask && (cur&(mask&-mask))) {ok=0;break;}
            }
            if(ok) {
                degree[i]=d;
                adj[i]=cur;
                for(I j=i+1;j<k;j++) if((bits>>j)&1u) adj[j]|=1u<<i;
                enumerate(i+1,edges+pop[bits]);
                for(I j=i+1;j<k;j++) if((bits>>j)&1u) adj[j]^=1u<<i;
                adj[i]^=bits;
                if(stop)return;
            }
        }
        if(!bits)break;
    }
}
static int valid(Limits x) {
    return x.k>=3&&x.k<=MAXK&&x.mini<=x.maxi&&x.maxi<=x.k*(x.k-1)/2
        &&x.mind<x.k&&x.minm>=10&&x.minm<=x.maxm&&x.maxm<=55;
}
static U rnd(void) {
    seed^=seed<<13; seed^=seed>>7; seed^=seed<<17; return seed;
}
static void sample(I count) {
    I k=lim.k;
    for(I g=0;g<count && !stop;g++){
        I m=lim.mini+(I)(rnd()%(lim.maxi-lim.mini+1));
        for(;;){
            I low=k,high=0;
            for(I i=0;i<k;i++)adj[i]=0;
            for(I j=0;j<m;){
                I u=rnd()%k,v=rnd()%k;
                if(u==v||(adj[u]&(1u<<v))) continue;
                adj[u]|=1u<<v;adj[v]|=1u<<u;j++;
            }
            for(I i=0;i<k;i++){
                I d=pop[adj[i]];
                if(d<low)low=d;
                if(d>high)high=d;
            }
            if(low>=lim.mind && (!method||high-low<=method))break;
        }
        basegraph(m);
    }
}

#include "shapes.inc"
/* A heuristic duplicate filter only: collisions can lose samples. */
static U representatives[1u<<21];
static U scramble(U a) {
    a^=a>>23;a*=0x2127599bf4325c37ull;a^=a>>47;
    a*=0x9e3779b97f4a7c15ull;
    return a^(a>>32);
}
static I fresh_shape(I k) {
    U id=0;
    for(I root=0;root<k;root++){
        U cur[MAXK],nx[MAXK];
        for(I i=0;i<k;i++)cur[i]=scramble(pop[adj[i]]+1+17u*(root==i));
        for(I r=0;r<4;r++){
            for(I i=0;i<k;i++){
                U v=cur[i]*899128561ull;
                for(I j=adj[i];j;j&=j-1)v+=cur[__builtin_ctz(j)];
                nx[i]=scramble(v);
            }
            for(I i=0;i<k;i++)cur[i]=nx[i];
        }
        id+=cur[root];
    }
    id=scramble(id);
    if(!id)return 0;
    I p=id&((1u<<21)-1);
    while(representatives[p]){
        if(representatives[p]==id)return 0;
        p=(p+1)&((1u<<21)-1);
    }
    representatives[p]=id;
    return 1;
}
static void directed(I count) {
    if(method<10){sample(count);return;}
    __builtin_memset(representatives,0,sizeof(representatives));
    I skipped=0;
    for(I i=0;i<count && !stop;){
        I m=lim.mini+(I)(rnd()%(lim.maxi-lim.mini+1));
        I k=lim.k;
        I mode=method==10?(rnd()%10<6?5:((I)(rnd()%4)==3?0:1))
                :method==11?(rnd()%10<6?5:(I)(rnd()%3)):method-12;
        if(!draw_shape(k,m,mode)||!fresh_shape(k)){
            base_reps++; if(++skipped>5000u){printf("shape source exhausted\n");break;}
            continue;
        }
        skipped=0; i++;
        basegraph(m);
    }
}

int main(int argc,char **argv){
    if(argc!=26)return 2;
    budget=(long)strtoull(argv[25],0,0)*1000000l;
    I t[24]={0};
    for(int i=0;i<24;i++) {
        U arg=strtoull(argv[i+1],0,0);
        if(arg>0xffffffffu)return 2;
        t[i]=(I)arg;
    }
    left=(Limits){t[0],t[1],t[2],t[3],t[4],t[5]};
    right=(Limits){t[6],t[7],t[8],t[9],t[10],t[11]};
    L=t[12];hashbits=t[13];capacity=t[14];goal=t[15];
    seed=t[16];limit1=t[17];limit2=t[18];method=t[19];
    capL=t[20];capR=t[21];minY=t[22];maxY=t[23];
    I order=left.k+right.k+2;
    if(!valid(left)||!valid(right)||order<13||!capL||capL>31||!capR||capR>55||maxY>1024||minY>maxY||L>15||L<1||
       ((limit1||limit2)&&!seed)||(!limit1&&left.k>8)||(!limit2&&right.k>8)||
       (limit1&&2*left.mini<left.k*left.mind)||(limit2&&2*right.mini<right.k*right.mind)||
       !goal||left.maxm>46||right.maxm>46||left.maxm>=capL+32||right.maxm>=capR+32||hashbits<18||hashbits>27||!capacity||capacity>620000000)return 3;
    lowbits=(1u<<(2*L+1))-1;hashmask=(1u<<hashbits)-1;
    heads=calloc(1u<<hashbits,sizeof(Bucket));
    table=calloc(capacity+1,sizeof(Entry));
    if(!heads||!table)return 4;
    for(I i=1;i<N;i++)pop[i]=__builtin_popcount(i);
    pw3[0]=1;
    for(I i=1;i<=MAXK;i++)pw3[i]=3u*pw3[i-1];
    for(I i=1;i<N;i++)trit[i]=3u*trit[i>>1]+(i&1u);
    for(I i=1;i<LS;i++){
        xpos[i]=2*xpos[i>>2]+(i&1u);zpos[i]=2*zpos[i>>2]+((i>>1)&1u);
        tpos[i]=trit[xpos[i]]+trit[zpos[i]];sz[i]=pop[xpos[i]]+pop[zpos[i]];
    }
    collect=1;lim=left;prepare_groups(lim.k);
    if(limit1)directed(limit1);else enumerate(0,0);
    report();
    if(stop==2) {printf("prefix stored at capacity\n");stop=0;fill=0;}
    if(!stop) {
        collect=0;graphs=seen=eligible=passed=0;
        lim=right;prepare_groups(lim.k);
        if(limit2)directed(limit2);else enumerate(0,0);
        report();
    }
    if(stop>=2)return 5;
    if(timed_out)printf("timed sample only, partial coverage\n");
    printf("best=%u mask=%llu minerr=%llu\n",best,best_mask,minerr);
    for(I x=0;x<64;x++) if(residuals[x])printf("bin %u %llu\n",x,residuals[x]);
    return 0;
}
