/* Independent auxiliary integer implementation of the dual bounds, sections
 * and componentwise moments of replay_balance.py. No search routines or
 * persisted tables. The caller recomputes the trigonometric constants, the
 * reach bounds, the planarity checks and the partition data in Python.
 * Compile only with signed overflow trapping. */
typedef long long L;
typedef __int128 J;
#define S 10000000LL
#define A 2880
#define B 1000000000LL
#define W 100000000LL
#define SS (S*S)
#define OK(z) do{if(!(z))__builtin_trap();}while(0)
static L low(L x,L y){return x<y?x:y;}
static L high(L x,L y){return x>y?x:y;}
static L safe(J t){
    OK(t>=-8000000000000000000LL && t<=8000000000000000000LL);
    return (L)t;
}
static J flr(J u,J v){
    OK(v>0);return u>=0?u/v:-1-((-1-u)/v);
}
static J clg(J u,J v){return -flr(-u,v);}
static L down(J u,J v){return safe(flr(u,v));}
static L up(J u,J v){return safe(clg(u,v));}
static L root(J z){
    OK(z>=0);
    if(!z)return 0;
    unsigned long long u=(unsigned long long)(z>>64);
    int bits=(u?128-__builtin_clzll(u):64-__builtin_clzll((unsigned long long)z));
    OK(bits<125);
    L a=1LL<<((bits+1)/2);
    for(;;){
        L b=(a+safe(z/a))/2;
        if(b>=a)return a+((J)a*a<z);
        a=b;
    }
}
/* K_s is the squared norm, H_s a lower scalar product. */
void span_bounds(const L*K,const L*H,const L*v,const L*params,L n,L*matrix){
    for(int i=0;i<405;i++)matrix[i]=-12*S;
    for(int i=0;i<n;i++,params+=3){
        L a=params[0],p=params[1],G=params[2];
        OK(a>=S/5&&a<4*S&&p>=0&&p<=2*S&&G==S-p*p/a&&G>=0);
        for(L e=0;e<=4;e++){
            L nu=e*a+2*(4-e)*S;
            L T=e*S+up((4-e)*(4-e)*SS,4*a);
            J h=(J)4*p*p*(4*e*a+(4-e)*(4-e)*S)*S;
            J nu2=(J)nu*nu;
            for(L s=0;s<81;s++){
                L k=K[s],d=H[s];
                OK(k>=S&&k<=50*S&&d>=-10*S&&d<=10*S);
                L rad=up(T*k,S);
                J u=nu2*a;
                if(d>=0||h>=(u/k)*d*d+clg((u%k)*d*d,k)){
                    rad-=down(nu2*d*d,(J)16*a*SS);
                }
                OK(rad>=0);
                L center=down((4+e)*v[s],4)+down((J)nu*p*d,4*a*S);
                L m=down((J)S*(center-root((J)G*rad)),4*S-a);
                L j=e*81+s;
                matrix[j]=high(matrix[j],m);
            }
        }
    }
}
/* Each component of the optional terminal-depth dual may be checked
 * separately. The table layout is (upper cos, C_1, C_2). */
static L ac(const L*table,L dot){
    if(dot<=-S)return A;
    if(dot>=S)return 0;
    L a=0,b=A;
    while(b-a>1){
        L i=(a+b)/2;
        if(table[i]>dot)a=i;else b=i;
    }
    return b;
}
static L prev(const L*table,L j,L r,L dz,L dt,L dif,L l){
    OK((j==1||j==2)&&l>0&&dif>=0&&dif<=A);
    L start=table[(A-ac(table,dt))/(j+2)];
    if(j==2)start=start*start/S;
    L h=S;
    L attempts[3]={start,high(4*S/10,start-7*S/100),low(S,start+6*S/100)};
    const int grid[11]={2,4,6,8,12,16,24,32,48,64,96};
    for(int m=0;m<3;m++){
        L p=attempts[m],den=(j==1?2*p:4*p-S);
        if(den<=0)continue;
        L rho=(j==1?up(p,2):up(2*p*p,den))+1;
        L chi=SS/den;
        for(int i=0;i<11;i++){
            L b=grid[i]*S/16;
            L a=b*chi,y=-S*dz-b*dt;
            J D=(J)(SS+b*b)*SS+(J)a*a+(J)2*b*SS*table[dif]+(J)2*a*y;
            L length=root(D);
            L value=0;
            if(length){
                int angle=ac(table,-up((J)(a+y)*S,length));
                value=up((J)r*length*table[j*(A+1)+angle],(J)SS*S);
            }
            value+=up((J)b*(rho*r-2*l*S),SS);
            h=low(h,value);
        }
    }
    return high(h,0);
}
static L previous_d(const L*tab,L step,L r,L dt,L l,L axis){
    return up((J)S*prev(tab,step,r,dt,dt,0,l),axis);
}
/* For a fixed pair of endpoint depths supply all certified supporting lines
 * on this side. Columns d, intercept, previous, fixed, |z-t|, scale, dot. */
static void envelope(const L*tab,const L*line,L count,L lo,L hi,L improve,
               L step,L r,L dt,L ell,L*result){
    for(L m=0;m<count;m++){
        const L *k=line+7*m;
        L d=k[0],last=k[1],pen=k[2],other=k[3];
        for(L q=0;q<count;q++){
            L p=d-line[7*q];
            last=low(last,line[7*q+1]+up((J)p*(p>=0?hi:lo),S));
        }
        last=high(last,other);
        if(improve&&pen>last){
            L u=prev(tab,step,r,k[6],dt,k[4],ell);
            pen=low(pen,up((J)k[5]*u,S));
        }
        result[m]=high(last,pen);
    }
}
static L downroot(L v){OK(v>=0);return v?root((J)v+1)-1:0;}
typedef struct{J x,y,r2;L weight;} Moments;
static void add(Moments*sum,J a,J b,L factor,L weight){
    L x=up(a*factor,10*SS);
    L y=down(b*factor,10*SS);
    sum->x+=(J)x*weight;
    sum->y+=(J)y*weight;
    sum->r2+=((J)x*x+(J)y*y)*weight;
    sum->weight+=weight;
}
static void slice(const L*lines,L count,const L*intercepts,const L*segments,L m,
          const L*interval,Moments*mom,L*out){
    L l=interval[0],h=interval[1],p=interval[2],q=interval[3];
    L group=interval[4],v=interval[5],z=interval[6];
    OK(v>0&&v<=100*S&&z>=0&&l>=0&&h>=l&&h<S);
    J best=(J)1<<115;
    L u=-1;
    for(L i=0;i<count;i++){
        J a=(J)2*S*intercepts[i]-(J)lines[7*i]*(l+h);
        if(a<best){best=a;u=i;}
    }
    OK(u>=0);
    L d=lines[7*u],e=intercepts[u];
    L E=e-down((J)d*l,S),F=e-down((J)d*h,S);
    J aa=(J)S*E,bb=0,cc=(J)S*F,dd=0;
    L a=0,b=0;
    for(L i=m-1;i>=0;i--){
        L P=segments[i*3]-E,U=segments[i*3+1]-F,j=segments[i*3+2];
        if(P<0||U<0)continue;
        OK(P>=a&&U>=b&&j>=0&&j<=S);
        if(P==a&&U==b)continue;
        L g=downroot(down((J)SS*v,v+j));
        L r=downroot(down((J)S*j*j,v+j));
        OK(g<=S&&(J)g*g*j+(J)r*r*S<=(J)j*SS);
        aa+=(J)(P-a)*(S-g);bb+=(J)(P-a)*r;
        cc+=(J)(U-b)*(S-g);dd+=(J)(U-b)*r;
        a=P;b=U;
    }
    if(group==-1){
        out[0]=up(aa*W,SS);out[1]=down(bb*W,SS);
    }else{
        add(mom+group,aa,bb,z,p);add(mom+group,cc,dd,z,q);
    }
}
static void finish(Moments*sum,L*row){
    L w=sum->weight;
    OK(w>0);
    L x=up(sum->x,w),y=down(sum->y,w);
    J a=(J)x*x,b=(J)(x-1)*(x-1);
    J sq=clg(sum->r2,w)-(a>b?b:a)-(J)y*y;
    row[0]=x;row[1]=y;row[2]=root(sq);
}
static void push(L*top,L d){
    for(int i=0;i<3;i++){
        if(d>top[i]){L a=top[i];top[i]=d;d=a;}
    }
}
void evaluate(const L*table,const L*header,const L*ticks,const L*dep,const L*lines,
               const L*segments,const L*intervals,L*out){
    L k=header[0],extra=header[1],r=header[2],dt=header[3],ax=header[4],core=header[5];
    L n=header[6],count=header[7],m=header[8],cells=header[9],groups=header[10];
    OK(2<=k&&k<=3&&0<=extra&&extra<=2&&1<=n&&n<=17);
    OK(ax>0&&0<count&&count<=96&&m>0&&2<=cells&&cells<=512&&1<=groups&&groups<=16);
    for(L j=0;j<n;j++,out+=5+3*groups){
        L l=ticks[j],h=ticks[j+1],ell=down(l*ax,S);
        L improve=ell>0&&extra!=1;
        L pre=dep[k-1];
        if(improve)pre=low(pre,previous_d(table,k-1,r,dt,ell,ax));
        for(int i=2;i<5;i++)out[i]=core;
        for(L i=0;i<k-1;i++)push(out+2,dep[i]);
        push(out+2,pre);push(out+2,h);
        if(extra)push(out+2,extra==1?dep[k-1]:h);
        L bounds[96];
        envelope(table,lines,count,extra==2?ticks[0]:l,h,improve,k-1,r,dt,ell,bounds);
        Moments buckets[16];
        for(L i=0;i<groups;i++)buckets[i]=(Moments){0,0,0,0};
        for(L u=0;u<=cells;u++){
            const L *slice0=intervals+7*u;
            OK((u==cells&&slice0[4]==-1)||(u<cells&&slice0[4]>=0&&slice0[4]<groups));
            slice(lines,count,bounds,segments+3*u*m,m,slice0,buckets,out);
        }
        for(L i=0;i<groups;i++)finish(buckets+i,out+5+3*i);
    }
}

