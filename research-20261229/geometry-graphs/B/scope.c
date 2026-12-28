/* Diagnostic only. Integer weights approximate search priorities. */
#define main ternary_main
#include "ternary.c"
#undef main
#include "shapes.inc"

static U countBy[12][10],weightBy[12][10],rawW[12][10],attachBy[32],heightBy[52];
static U histCounts[52];
static void assess(I edges) {
    I k=lim.k,n=1u<<k,v=n-1;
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
    expand3(wired,k);
    for(I a=0;a<n;a++){
        I t=v^a;
        for(I b=t;;b=(b-1)&t){
            coeff[trit[a]+2*trit[b]]=h2[t^b]<<(es[a]+es[b]);
            if(!b)break;
        }
    }
    I l=k>LO?LO:k, hi=k-l, low=1u<<(2*l);
    expand4(coeff,hi,pw3[l]);
    for(I u=0;u<(1u<<(2*hi));u++){
        if(xpos[u]<zpos[u])continue;
        I x0=xpos[u]<<l, z0=zpos[u]<<l, m0=edges+sz[u], y0=tpos[u]*pw3[l];
        if(m0>lim.maxm||m0+2*l<lim.minm)continue;
        __builtin_memcpy(work,coeff+u*pw3[l],pw3[l]*sizeof(U));
        expand4(work,l,1);
        for(I i=0;i<low;i++){
            I x=x0+xpos[i],z=z0+zpos[i];
            I m=m0+sz[i];
            if(!z||x<z||m<lim.minm||m>lim.maxm) continue;
            seen++;
            U y=wired[y0+tpos[i]],b=work[i];
            if(y<=(1ull<<(m-1))||y>=(1ull<<m)||!b||b>=y)continue;
            I a1=__builtin_ctzll(y);

            if(!useful(y,b))continue;
            I a2=__builtin_ctzll(b),hy=m-a1,hb=m-a2,height=hy>hb?hy:hb;
            if(hy<12||hb<12||height>42)continue;
            I yy=((y*32)>>m);
            if(yy<18||yy>=30)continue;
            I bb=(b*16)>>m;
            if(bb>=10)continue;
            I gap=hy<hb?hb-hy:hy-hb;
            I band=height+(gap>=2 ? (gap-1)/2:0);
            U W=band<=44 ? (1ull<<(44-band)):0;
            rawW[yy-18][bb]+=1ull<<(44-height);
            weightBy[yy-18][bb]+=W;
            countBy[yy-18][bb]++;
            heightBy[height]+=W;
            histCounts[height]++;
            attachBy[m-edges]+=W;
        }
    }
}
int main(int argc,char**argv) {
    if(argc!=6)return 2;
    I k=strtoull(argv[1],0,0),lo=strtoull(argv[2],0,0),hi=strtoull(argv[3],0,0);
    I nr=strtoull(argv[4],0,0),pattern=strtoull(argv[5],0,0);
    if(k<10||k>12||lo<2*k-2||hi>2*k+6||nr>2000||!nr)return 3;
    lim=(Limits){k,lo,hi,3,lo,hi+12};
    for(I i=1;i<N;i++)pop[i]=__builtin_popcount(i);
    pw3[0]=1;
    for(I i=1;i<=MAXK;i++)pw3[i]=3u*pw3[i-1];
    for(I i=1;i<N;i++)trit[i]=3u*trit[i>>1]+(i&1u);
    for(I i=1;i<LS;i++){
        xpos[i]=2*xpos[i>>2]+(i&1u);zpos[i]=2*zpos[i>>2]+((i>>1)&1u);
        tpos[i]=trit[xpos[i]]+trit[zpos[i]];sz[i]=pop[xpos[i]]+pop[zpos[i]];
    }
    for(I mode=0;mode<8;mode++) if((pattern>>mode)&1u)for(I m=lo;m<=hi;m++){
        __builtin_memset(weightBy,0,sizeof(weightBy));
        __builtin_memset(countBy,0,sizeof(countBy));
        __builtin_memset(rawW,0,sizeof(rawW));
        __builtin_memset(attachBy,0,sizeof(attachBy));
        __builtin_memset(heightBy,0,sizeof(heightBy));
        __builtin_memset(histCounts,0,sizeof(histCounts));
        seed=753190371u + 811u*(128*mode+16*k+m);
        long start=clock();
        I take=0;
        for(;take<nr;take++){
            if(!draw_shape(k,m,mode))break;
            assess(m);
        }
        if(!take){printf("skip %u %u %u\n",k,mode,m);continue;}
        U total=0,cnt=0,we=0,mid=0;
        for(I j=0;j<12;j++)for(I i=0;i<10;i++){
            total+=weightBy[j][i];
            cnt+=countBy[j][i];
            we+=rawW[j][i];
            if(j>=3&&j<=7&&i<=4)mid+=weightBy[j][i];
        }
        long elapsed=clock()-start;
        printf("summary %u %u %u %u %ld %llu %llu %llu %llu\n",
            k,mode,m,take,elapsed,cnt,total,we,mid);
        printf("heights");
        for(I i=16;i<43;i++)printf(" %llu:%llu",histCounts[i],heightBy[i]);
        printf("\nspokes");
        for(I i=0;i<2*k+1;i++)printf(" %llu",attachBy[i]);
        printf("\nprofile");
        for(I j=0;j<12;j++)for(I i=0;i<10;i++)printf(" %llu",weightBy[j][i]);
        printf("\n"); fflush((void*)0);
    }
    return 0;
}
