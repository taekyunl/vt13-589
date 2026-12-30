namespace pairm {
using Msk=unsigned long long;
Msk delta[N+K],base0;
Edge opts[64][15];
int idx[10][10];
inline Msk tag(int y){
 unsigned mask=0;int m=0;
 for(int j=0;j<12;j++)if(y>>j&1){mask|=1u<<(j-m);++m;} assert(m==3);
 Msk bits=0;
 for(unsigned i=mask;i;i&=i-1)for(unsigned j=i&(i-1);j;j&=j-1)
  bits|=1ULL<<idx[__builtin_ctz(i)][__builtin_ctz(j)];
 return bits;
}
void init(Table& root){
 int n=0;
 for(int i=0;i<10;i++)for(int j=i+1;j<10;j++)idx[i][j]=n++;
 assert(n==45);
 vector<int> site[N+K];unsigned ct[64]={};int minfee[64];fill_n(minfee,64,100000000);
 for(int j=79;j<K;j++){
    Msk d=tag(columns[j]);
    delta[N+j]=d;base0^=d;
    for(;d;d&=d-1){
      int i=__builtin_ctzll(d);minfee[i]=min(minfee[i],(int)price[columns[j]]);
    }
 }
 for(int x=0;x<N;x++)if(wt(x)==3||wt(x)==4){
    for(int y:outputs[x])if(wt(y)==3)delta[x]^=tag(y);
    if(wt(x)==3){
       if(!usedEdges[x])assert(!delta[x]);
    }else if(delta[x]){
       assert(__builtin_popcountll(delta[x])==1);
       int i=__builtin_ctzll(delta[x]);
       assert(ct[i]<10);
       opts[i][ct[i]++]={x,(int)cost[x]};
    }
 }
 int proj[45][4]{}; int nr[45]{};
 int pos[M]{};
 for(int j=13;j<79;j++)pos[columns[j]]=j;
 for(int i=0;i<10;i++)for(int k=i+1;k<10;k++){
    int z=idx[i][k];
    for(int a:{i,i+1})for(int b:{k,k+1})if(a<b){
       int j=pos[(1<<a)|(2<<b)];assert(j);
       proj[z][nr[z]++]=j;
    }
 }
 for(int x=0;x<N;x++)if(wt(x)==3)for(Msk b=delta[x];b;b&=b-1){
   int z=__builtin_ctzll(b);
   bool ok=false;
   for(int j=0;j<nr[z];j++)for(int y:outputs[x])ok|=(y==columns[proj[z][j]]);
   assert(ok);
 }
 int loc[N],bit[N];
 for(int j=79;j<K;j++)for(int k=0;k<14;k++){
    int x=edges[j][k].code;loc[x]=j;bit[x]=1u<<k;
 }
 for(int i=0;i<45;i++){
   assert(ct[i]==10);
   root.options[320+i]=(2048<<nr[i])-1;
   for(int u=0;u<N+K;u++)if(u>=N||wt(u)<=4){
      int bits=1024;
      for(int k=0;k<nr[i];k++)if(compatible[u].options[proj[i][k]])bits|=2048<<k;
      for(int k=0;k<10;k++){
        int x=opts[i][k].code;
        if(compatible[u].options[loc[x]]&bit[x])bits|=1u<<k;
      }
      compatible[u].options[320+i]=bits;
   }
   for(int t=0;t<(int)affordable.size();t++){
     int upper=(t/4+1)*stride-1;
     int bits=(minfee[i]-(t&1?reserveFee:0)<=upper)?1024:0;
     for(int k=0;k<10;k++)if(opts[i][k].fee<=upper)bits|=1u<<k;
     affordable[t].options[320+i]=bits|0x7800;
   }
 }
 for(int i=0;i<10;i++){
    int lane=i+45;
    for(int x=0;x<N;x++)if(wt(x)==4 || (wt(x)==3&&!usedEdges[x])){
      assert(!trit::delta[x].b);
      if(trit::delta[x].a&(1u<<i)){
        assert(ct[lane]<14);
        opts[lane][ct[lane]++]={x,(int)cost[x]};
      }
    }
    assert(ct[lane]==12);
    root.options[320+lane]=(1<<ct[lane])-1;
    for(int u=0;u<N+K;u++)if(u>=N||wt(u)<=4){
      int bits=0;
      for(int k=0;k<ct[lane];k++){
        int x=opts[lane][k].code;
        if(compatible[u].options[loc[x]]&bit[x])bits|=1u<<k;
      }
      compatible[u].options[320+lane]=bits;
    }
    for(int t=0;t<(int)affordable.size();t++){
      int upper=(t/4+1)*stride-1;
      int bits=0;
      for(int k=0;k<ct[lane];k++)if(opts[lane][k].fee<=upper)bits|=1u<<k;
      affordable[t].options[320+lane]=bits;
    }
  }
}
inline int pivot(Msk d,Msk two,const Table& s,const Table& yes,const Table& cap,Table& t,int j){
 Msk match=0,dead=0;
 for(int k=0;k<2;k++){
   int o=320+32*k;
   auto m=_mm512_ternarylogic_epi32(_mm512_load_si512(s.options+o),_mm512_load_si512(yes.options+o),_mm512_load_si512(cap.options+o),0x80);
   _mm512_store_si512(t.options+o,m);
   dead|=(Msk)_mm512_cmpeq_epi16_mask(m,_mm512_setzero_si512())<<(32*k);
   auto one=_mm512_cmpeq_epi16_mask(_mm512_popcnt_epi16(m),_mm512_set1_epi16(1));
   auto hole=_mm512_test_epi16_mask(m,_mm512_set1_epi16(0xfc00));
   if(k==1){
       if((two>>32)&one)return -2;
       unsigned exact=_mm512_cmpeq_epi16_mask(_mm512_popcnt_epi16(m),_mm512_set1_epi16(2));
       unsigned force=(two>>32)&exact;
       match|=(Msk)((one&(~hole | 0xffffe000))|force)<<32;
   }else match|=one&~hole;
 }
 if(d&dead)return -2;
 if(d&match){
    int l=320+__builtin_ctzll(d&match);
    // Do not narrow the stored lane: a second obligatory label must survive.
    return l;
  }
 return -1;
}
}

