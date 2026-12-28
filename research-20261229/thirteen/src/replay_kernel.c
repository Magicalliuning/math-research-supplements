/*
 * Optional arithmetic implementation of two independent reader operations.
 * No proposals, solver tables, host floating point, file or network access.
 * Compile with -ftrapv; the mathematical checker can always run without C.
 * C types are signed. All products of three coordinates and all moments use
 * 128 bits. Input array contents are constructed by integer_backend.py.
 */
typedef long long I;
typedef __int128 Z;
#define Q 10000000LL
#define M (3*Q)
#define R 1440
#define N (R*2)
#define STR (N+1)
static I smaller(I x,I y){return x<y?x:y;}
static I larger(I x,I y){return x>y?x:y;}
static I mag(I x){return x<0?-x:x;}
static I floor_div(Z v,I w){
    if(w<=0)__builtin_trap();
    Z r=v/w;
    if(r<-8000000000000000000LL||r>8000000000000000000LL)__builtin_trap();
    return (I)r-((v<0)&&(v%w!=0));
}
static I ceil_div(Z v,I w){return -floor_div(-v,w);}
typedef struct {I l,h;} Pair;
static Pair prod(Pair a,Pair b){
    I c=a.l*b.l,d=a.l*b.h,e=a.h*b.l,f=a.h*b.h;
    return (Pair){floor_div(smaller(smaller(c,d),smaller(e,f)),Q),
                  ceil_div(larger(larger(c,d),larger(e,f)),Q)};
}
static I clamp(I t){
    if(t<0||t>3*R)__builtin_trap();
    return smaller(t,2*N-t);
}
static Pair cos_range(const I*g,I l,I h){
    I t=larger(mag(l),mag(h));
    I u=smaller(clamp(mag(l)),clamp(mag(h)));
    return (Pair){t<N?g[t]:-Q,(l<=0&&h>=0)?Q:g[STR+u]};
}
static Pair sin_range(const I*g,I l,I h){
    if(l>=-R&&h<=3*R)return cos_range(g,R-h,R-l);
    if(l>=-3*R&&h<=R){
        Pair v=cos_range(g,R+l,R+h);
        return (Pair){-v.h,-v.l};
    }
    return (Pair){-Q,Q};
}
static int ang(const I*g,I x){
    if(x>=Q)return 0;
    if(x<=-Q)return N;
    int l=0,r=N;
    while(l<r){
        int j=(r+l)/2;
        if(g[STR+j]<=x)r=j;else l=j+1;
    }
    return l;
}
static I upper(const I*g,I k,I t){
    if(t<0||t>N||k<0||k>4)__builtin_trap();
    return g[(k+2)*STR+t];
}
/* At a fixed directional pair, certify one intermediate projection.
   Columns of spheres are (4Q-a,a,b,radiusU,radiusV). */
static I component(const I*g,I c,I d,I j,I count,const I*caps){
    I best=-10000*Q;
    for(I i=0;i<count;i++,caps+=5){
        I den=caps[0],a=caps[1],b=caps[2];
        I y=!j?floor_div(2*Q*c+b*d,den)-caps[3]:
            floor_div((Z)a*Q*c+(Z)2*Q*b*d,a*den)-caps[4];
        best=larger(best,y);
    }
    (void)g;
    return best;
}
int high_support(const I*g,const I*p,const I*z,I*numer,I count){
    I l=p[0],h=p[1],beta=p[2],bhi=p[3],last=p[4];
    Pair bend={p[5],p[6]},cb=cos_range(g,beta,bhi),sb=sin_range(g,beta,bhi);
    const I*x=p+16,*y=x+5*p[10];
    for(I i=0;i<count;i++){
        I a=mag(z[i]),b=smaller(N,larger(mag(l-z[i]),mag(h-z[i])));
        if(a>N||l-z[i]<-3*R||h-z[i]>3*R)return 0;
        Pair cp=cos_range(g,l-z[i],h-z[i]),sp=sin_range(g,l-z[i],h-z[i]);
        I m=prod(cp,cb).l-prod(bend,prod(sp,sb)).h;
        I d=smaller(smaller(last+a,bhi+b),ang(g,m));
        I root=upper(g,0,a),mid=upper(g,2,b);
        /* The first triple has two true internal points and no twigs.
           Each internal point in the second triple may have one-step twigs. */
        I peak=larger(p[9]*upper(g,4,d),larger(p[7]*root,p[8]*mid));
        for(I j=0;j<2;j++){
            I cap=upper(g,1+j,a);
            if(p[7]*cap>peak){
                I low=component(g,g[a],g[b],j,p[10],x);
                peak=larger(peak,p[7]*smaller(cap,-low));
            }
            cap=upper(g,2+j,b);
            if(p[8]*cap>peak){
                I low=component(g,g[b],g[d],j,p[11],y);
                peak=larger(peak,p[8]*smaller(cap,ceil_div(p[14+j]-low,2)));
            }
        }
        numer[i]=ceil_div(peak,Q);
    }
    return 1;
}

/* Integrate a single strip, with no original-vertex tail surcharge.
   Integer x represents three times the depth, and y is in units 1/Q.
   Line reconstruction uses the caller's actual certified support list. */
typedef struct {I u,v;} Ln;
typedef struct {
    I h,f,a,b,c0,c1,outer,end,n;
} Strip;
static I value(Ln w,I x){return w.u*M-x*w.v;}
static Ln best(const I*L,I k,I x){
    Ln a={L[0],L[1]};I minimum=value(a,x);
    for(I j=1;j<k;j++){
        Ln b={L[2*j],L[2*j+1]};
        I v=value(b,x);
        if(v<minimum){a=b;minimum=v;}
    }
    return a;
}
static I bound(const Strip*b,I i,I x){
    if(i)return b->c1+ceil_div((b->c1-b->b)*x,3*b->a);
    return b->c0+floor_div((b->c0-b->f)*x,3*b->h);
}
static I dist(const Strip*b,I x,I y,I up){
    Z v=3*((Z)b->h*b->b-(Z)b->a*b->f-(Z)(b->h-b->a)*y)+(Z)x*(b->b-b->f);
    return up?ceil_div(v,M):floor_div(v,M);
}
static Pair edges(const Strip*b,const I*bank,I count,I l,I h,I t,I far){
    Ln e=best(bank,count,t);
    I use=far?(Z)M*bound(b,0,t)>-value(e,t):
                  (!b->outer&&(Z)M*bound(b,1,t)<value(e,t));
    I a=use?bound(b,!far,l):((far?-1:1)*ceil_div(value(e,l),M));
    I c=use?bound(b,!far,h):((far?-1:1)*ceil_div(value(e,h),M));
    return (Pair){dist(b,l,a,far),dist(b,h,c,far)};
}
static Z moment(I l,I h,I x,I y){
    if(mag(x)>100*Q||mag(y)>100*Q)__builtin_trap();
    return (h-l)*((Z)(3*l+h)*x*x+(Z)2*(l+h)*x*y+(Z)(l+3*h)*y*y);
}
int balance(const I*info,const I*plus,I np,const I*minus,I nm){
    Strip b={info[0],info[1],info[2],info[3],info[4],info[5],info[6],info[7],info[8]};
    if(b.h<=b.a||b.a<=0||b.h>=4*Q||b.end>20*Q||b.end<b.h||b.n<1||
       b.n>1000||np<1||nm<1)return 0;
    if(b.outer){
        Ln z=best(plus,np,b.h);
        if(dist(&b,b.h,ceil_div(value(z,b.h),M),0)<=0||
           dist(&b,b.end,ceil_div(value(z,b.end),M),0)<=0)return 0;
    }
    Z credit=0;
    for(I k=0;k<2;k++){
        I start=k?b.h:b.a,end=k?b.end:b.h;
        for(I j=0;j<b.n;j++){
            I l=start+(end-start)*j/b.n,r=start+(end-start)*(j+1)/b.n;
            if(l>=r)continue;
            I mid=(l+r)/2;
            Pair z=edges(&b,plus,np,l,r,mid,0);
            if(!k){
                if(z.h<=0)continue;
                if(z.l<0){l+=ceil_div(-(Z)z.l*(r-l),z.h-z.l);z.l=0;}
                credit+=moment(l,r,z.l,z.h);
            }else{
                if(z.l<0||z.h<0)z=edges(&b,plus,np,l,r,l,0);
                if(z.l<0||z.h<0)z=(Pair){0,0};
                Pair w=edges(&b,minus,nm,l,r,mid,1);
                credit+=moment(l,r,z.l,z.h)-moment(l,r,larger(z.l,w.l),larger(z.h,w.h));
            }
        }
    }
    return credit>0;
}
