/* Second pass: retain profiles with no small common odd divisor, measure
   near matches in units of each pair's 2-adic grid, and probe stored prefixes
   even if capacity is reached. All acceptance tests use the unreduced equality.
   As in the first pass this is not an exhaustive procedure. */
/* Wave 2. Adapted from half_conn_span/join_index.c. Allow balanced 9+10,10+10 internal splits for orders 21,22. */
/* Prefetched two-terminal matching. See BUCKET.md. See JOIN.md, SEARCH.md.
   Single-threaded. No external inputs. Random or orderly enumeration. */
extern int printf(const char *, ...);
extern int fflush(void *);
extern void *calloc(unsigned long, unsigned long);
extern unsigned long long strtoull(const char *, char **, int);
extern long clock(void);
typedef unsigned int I;
typedef unsigned long long U;
typedef unsigned __int128 Q;
_Static_assert(sizeof(U)==8 && sizeof(I)==4,"word size");
#define MAXK 11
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
static U h[N],h2[N],di[N],rows[N],mat[N*N];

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
    I info=(r->tag<<13)|(I)(r->bits>>64);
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
        I tag=p.info>>13;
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
        I high=p.info&8191u;
        Q full=p.bits|((Q)high<<64);
        I mp=__builtin_popcountll(p.bits)+__builtin_popcount(high);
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
static inline void transform(U *p,I n,I step) {
    for(I s=step;s<n;s<<=1)
        for(I i=0;i<n;i+=2*s)
            for(I j=i;j<i+s;j++){
                U a=p[j], b=p[j+s];
                p[j]=a+b;p[j+s]=a+2*b;
            }
}
static void report(void) {
    printf("%s graphs %llu pairs %llu kept %llu uniqueLeft %u duplicates %llu probes %llu keys %llu hits %u admitted %llu cpu_us %ld\n",
        collect?"store":"match",graphs,seen,eligible,used,dedup,probes,matched,hits,passed,clock());
    fflush((void*)0);
}
static void basegraph(I edges) {
    const I k=lim.k,n=1u<<k,v=n-1;
    Q init=0;
    I pos=0;
    graphs++;
    if(graphs==1||!(graphs%(k>=10?64:256))) report();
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
        di[a]=h[v^a]<<es[a];
    }
    __builtin_memset(mat,0,(unsigned long)n*n*sizeof(U));
    for(I a=0;a<n;a++){
        I t=v^a;
        for(I b=t;;b=(b-1)&t){
            mat[a*n+b]=h2[t^b]<<(es[a]+es[b]);
            if(!b)break;
        }
    }
    transform(mat,n*n,n);
    for(I x=1;x<n;x++){
        if(edges+pop[x]+1>lim.maxm||edges+pop[x]+k<lim.minm) continue;
        for(I a=0;a<n;a++) rows[a]=di[a]<<pop[x&a];
        transform(rows,n,1);
        transform(mat+x*n,n,1);
        for(I z=1;z<=x;z++){
            I m=edges+pop[x]+pop[z];
            if(m<lim.minm||m>lim.maxm)continue;
            seen++;
            U y=rows[z],b=mat[x*n+z];
            if(y<=(1ull<<(m-1))||y>=(1ull<<m)||!b||b>=y) continue;
            I a1=__builtin_ctzll(y),a2=__builtin_ctzll(b);
            if(m<1+a1+L)continue;
            eligible++;
            Q code=init|((Q)x<<pos)|((Q)z<<(pos+k));
            int s=(int)a2-(int)a1;
            I A=(I)(y>>a1), D=(I)(b>>a2);
            I height=m-(a1<a2?a1:a2);
            if(height>(collect?capL:capR))continue;
            if((Q)y*1024<((Q)minY<<m)||(Q)y*1024>((Q)maxY<<m))continue;
            if(!useful(y,b))continue;
            passed++;
            I sig=collect?A*inverse(D):D*inverse(A);
            schedule(y,b,m,code,s,sig);
            if(stop)return;
        }
    }
    flush_batch();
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
        &&x.mind<x.k&&x.minm>0&&x.minm<=x.maxm&&x.maxm<=55;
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
int main(int argc,char **argv){
    if(argc!=25)return 2;
    I t[24]={0};
    for(int i=0;i<argc-1;i++) {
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
       !goal||hashbits<18||hashbits>27||!capacity||capacity>360000000)return 3;
    lowbits=(1u<<(2*L+1))-1;hashmask=(1u<<hashbits)-1;
    heads=calloc(1u<<hashbits,sizeof(Bucket));
    table=calloc(capacity+1,sizeof(Entry));
    if(!heads||!table)return 4;
    for(I i=1;i<N;i++)pop[i]=__builtin_popcount(i);
    collect=1;lim=left;
    if(limit1)sample(limit1);else enumerate(0,0);
    report();
    if(stop==2) {printf("prefix stored at capacity\n");stop=0;fill=0;}
    if(!stop) {
        collect=0;graphs=seen=eligible=passed=0;
        lim=right;
        if(limit2)sample(limit2);else enumerate(0,0);
        report();
    }
    if(stop>=2)return 5;
    printf("best=%u mask=%llu minerr=%llu\n",best,best_mask,minerr);
    for(I x=0;x<64;x++) if(residuals[x])printf("bin %u %llu\n",x,residuals[x]);
    return 0;
}
