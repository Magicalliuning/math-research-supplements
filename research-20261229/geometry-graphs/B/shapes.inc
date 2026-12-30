/* Private experiment: sample near-regular interiors and measure Y,B
   in small exact bins. Mode 0 roughly matches the original generator.
   Other modes add regularity, triangles or cliques, or forbid triangles. */
static I draw_shape(I k,I m,I mode) {
    for(I attempt=0;attempt<4000;attempt++){
        I filled=0;
        for(I i=0;i<k;i++)adj[i]=0;
        if(mode==2||mode==3||mode==5||mode==6) {
            I r=mode==2?3u:4u;
            for(I i=0;i<k;i++) for(I j=i+1;j<k;j++){
                if(i/r!=j/r||(mode==5&&i/r>0)||(mode==6&&(j%4==3&&i%4==2)))continue;
                adj[i]|=1u<<j;adj[j]|=1u<<i;filled++;
            }
        }
        I bound=mode==0||mode==5||mode==6||mode==7 ? 2u:1u;
        if(mode!=0) {
            /* Minimise degree endpoints, with occasional off-balance edges. */
            for(;filled<m;filled++){
                I best_key=~0u,a=0,b=0;
                for(I i=0;i<k;i++)for(I j=i+1;j<k;j++){
                    if(adj[i]&(1u<<j))continue;
                    if(mode==4&&(i<k/2)==(j<k/2))continue;
                    I t=pop[adj[i]]+pop[adj[j]],key=512u*t+(I)(rnd()&((bound==1)?511u:2047u));
                    if(mode==7)key+=600*pop[adj[i]&adj[j]];
                    if(key<best_key){best_key=key;a=i;b=j;}
                }
                if(a==b)break;
                adj[a]|=1u<<b;adj[b]|=1u<<a;
            }
        }else{
            while(filled<m) {
                I u=rnd()%k,v=rnd()%k;
                if(u==v||(adj[u]&(1u<<v)))continue;
                adj[u]|=1u<<v;adj[v]|=1u<<u;filled++;
            }
        }
        if(filled!=m)continue;
        I low=k,high=0;
        for(I i=0;i<k;i++){
            I d=pop[adj[i]];
            if(d<low)low=d;
            if(d>high)high=d;
        }
        if(low<3||high-low>bound)continue;
        return 1;
    }
    return 0;
}
