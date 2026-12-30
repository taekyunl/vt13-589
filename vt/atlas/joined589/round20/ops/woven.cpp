#include <queue>
#if BATCH
#error "Batch units not supported"
#endif
#define DUAL 0
#define MULTI 0
#include <algorithm>
#include <iomanip>
#include <fstream>
#include <string>
#ifndef ORDER
#define ORDER 2
#endif
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <vector>
#ifdef NDEBUG
#error "Assertions required"
#endif
using namespace std;
using I = int64_t;
constexpr int M=4096, N=8192;
struct Triple {array<int,3> t; I fee;};
I a,base,bill,price[M],cost[N];
vector<Triple> triples;
vector<int> outputs[N],parents[M],columns;
inline int wt(int x){return __builtin_popcount(x);}
int rev(int x,int n){int y=0;while(n--){y=2*y+(x&1);x>>=1;}return y;}
int margin0;
void setup(){
 cin>>margin0;
 for(auto &x:price)cin>>x;
 for(auto &x:cost)cin>>x;
 assert(cin && cost[0]==0);
 for(int y=0;y<M;y++){
   assert(price[y]==price[y^(M-1)] && price[y]==price[rev(y,12)]);
   // Enumerate parents by inserting each possible bit in every gap.
   set<int> pre;
   for(int k=0;k<=12;k++)for(int b=0;b<=1;b++){
     int x=(y>>k)*2+b;
     pre.insert((x<<k)+(y%(1<<k)));
   }
   assert(pre.size()==14);
   for(int x:pre){outputs[x].push_back(y);parents[y].push_back(x);}
   if(wt(y)<=3)columns.push_back(y);
 }
 assert(columns.size()==299);
}
#include <omp.h>
#include <immintrin.h>
#include <limits>
constexpr int K = 299;
constexpr int C = 384;
constexpr int stride = 131072;
constexpr uint16_t ACTIVE = 0x8000;
struct alignas(64) Table {
  uint16_t options[C];
};
struct Edge { int code; int fee; };
Edge edges[K][15];
int margin;
Table compatible[N+K]; // one table per input or hole
vector<Table> affordable;
struct Piece { array<int,12> choice; int money; int h; };
int reserveFee=0; Table small[2], smallB[2];
vector<Piece> pieces;

Table prepare() {
  stable_sort(columns.begin(),columns.end(),[](int y,int z){
    if(wt(y)<2 || wt(z)<2)return wt(y)<wt(z);
#if ORDER==1
    if(wt(y)==wt(z))return price[y]>price[z];
#elif ORDER==2
    if(wt(y)==wt(z))return price[y]<price[z];
#elif ORDER==3
    if(wt(y)==wt(z))return ((y*127)%8191)<((z*127)%8191);
#elif ORDER==4
    return price[y]>price[z];
#endif
    return wt(y)<wt(z);});
  margin=margin0;Table root{};
  for (int j=0; j<K; ++j) {
    int y=columns[j];
    assert(j>=13 || wt(y)==(j==0 ? 0 : 1));
    root.options[j]=ACTIVE;
    for (int k=0;k<14;k++) {
      int x=parents[y][k];
      assert(wt(x)<=4);
      edges[j][k]={x,(int)cost[x]};
      bool allowed=wt(x)!=1;
      for(int t=2;t<=4;t++){
       int bad=(1<<(t-1))-1+(1<<t);
       if(x==bad||x==rev(bad,13))allowed=false;
      }
      if(allowed) root.options[j]|=uint16_t(1u<<k);
    }
    edges[j][14]={N+j,(int)price[y]};
    root.options[j]|=0x4000;
  }
  for (int z=0;z<N+K;z++) {
    if(z<N && wt(z)>4) continue;
    const auto &marked=z<N ? outputs[z] : vector<int>{columns[z-N]};
    bool intersect[N]={};
    for(int y:marked)for(int x:parents[y])intersect[x]=true;
    for(int j=0;j<K;j++) {
      if(binary_search(marked.begin(),marked.end(),columns[j])) continue;
      uint16_t allowed=ACTIVE|0x4000;
      for(int k=0;k<14;k++) if(!intersect[parents[columns[j]][k]]) allowed|=uint16_t(1u<<k);
      compatible[z].options[j]=allowed;
    }
  }
  reserveFee=1000000000;
  for(int j=0;j<K;j++)reserveFee=min(reserveFee,(int)price[columns[j]]);
  cout<<"Minimum low hole fee "<<reserveFee<<endl;
  affordable.resize(4*(margin/stride+1));
  for(int t=0;t<(int)affordable.size();t++) {
    I upper=(I(t/4)+1)*stride-1;
    for(int j=0;j<K;j++) {
      uint16_t b=ACTIVE;
      for(int k=0;k<15;k++) if(edges[j][k].fee-(k!=14 ? 0: (t&2)&&wt(columns[j])==2 ? 10678568 : (t&1)?reserveFee:0)<=upper) b|=uint16_t(1u<<k);
      affordable[t].options[j]=b;
    }
  }
  for(int i=0;i<C;i++)root.options[i]&=compatible[0].options[i];
  assert(root.options[0]==0);
  return root;
}
#include <random>
#include <cstring>
int target;
int path[12];
void partition(const Table &s,int left,int j,int holes) {
  while(j<13 && !s.options[j]) ++j;
  if(j==13){
    Piece w{};w.money=left;w.h=holes;
    int below=0;
    for(int i=0;i<12;i++){
      w.choice[i]=path[i];
      int f=path[11-i],r=f>=N?N:rev(f,13);
      if(!below && path[i]!=r){if(path[i]>r)return;below=1;}
    }
    pieces.push_back(w);return;
  }
  assert(s.options[j]&ACTIVE);
  for(unsigned bits=s.options[j]&0x7fff;bits;bits&=bits-1) {
    auto e=edges[j][__builtin_ctz(bits)];
    int discount=e.code>=N&&holes>0;
    int fee=e.fee-discount*reserveFee;
    if(fee>left)continue;
    Table child;
    for(int i=0;i<C;i++)child.options[i]=s.options[i]&compatible[e.code].options[i];
    for(int i=j;i<=12;i++)if(s.options[i]&&!child.options[i])path[i-1]=e.code>=N?N:e.code;
    partition(child,left-fee,j+1,holes-discount);
  }
}
#ifndef MULTI
#define MULTI 0
#endif
#ifndef CUT
#define CUT 1000000
#endif

constexpr int thresholds[]={300000,1500000,5000000,9000000};
Table under[2][4];
inline int select_row(const Table& s, const Table& filter, Table& kept, int needs,int budget) {
  long required=0;
  __m512i scores[10],low=_mm512_set1_epi16(-1);
  for(int j=0;j<10;j++) {
    auto m=_mm512_and_si512(_mm512_load_si512(s.options+32*j),_mm512_load_si512(filter.options+32*j));
    _mm512_store_si512(kept.options+32*j,m);
    auto count=_mm512_popcnt_epi16(m);
#if DUAL>0
    auto active=_mm512_test_epi16_mask(m,m);
    int last=0;
#pragma GCC unroll 4
    for(int a=0;a<4;a++){
      unsigned cheap=_mm512_test_epi16_mask(m,_mm512_load_si512(under[needs][a].options+32*j));
      required+=(thresholds[a]-last)*__builtin_popcount(active&~cheap);
      last=thresholds[a];
    }
#endif
    auto total=_mm512_sub_epi16(count,_mm512_set1_epi16(1));
#if MULTI>0
    auto t=_mm512_and_si512(m,_mm512_load_si512(small[needs].options+32*j));
    auto cheap=_mm512_popcnt_epi16(t);
    total=_mm512_add_epi16(total,_mm512_mullo_epi16(cheap,_mm512_set1_epi16(MULTI)));
#endif
    scores[j]=total;low=_mm512_min_epu16(low,scores[j]);
  }
  if(required>budget)return -2;
  auto half=_mm256_min_epu16(_mm512_extracti32x8_epi32(low,1),_mm512_castsi512_si256(low));
  auto part=_mm_min_epu16(_mm256_castsi256_si128(half),_mm256_extracti128_si256(half,1));
  const unsigned best=_mm_extract_epi16(_mm_minpos_epu16(part),0);
  if(best==65535)return -1;
  for(int j=0;j<10;j++) {
    unsigned test=_mm512_cmpeq_epi16_mask(scores[j],_mm512_set1_epi16(best));
    if(test)return 32*j+__builtin_ctz(test);
  }
  abort();
}
#include "../../../../beyond/cut/parity.inc"

#define PROBE
namespace look {
constexpr int L=M+N,INF=1100000000;
vector<int> ball[L],parents[M],conflict[L];
thread_local vector<int> options[M],rows,variables,core;
thread_local int amount[L],why[L],taken[M],live[M],single[M],pivot[L],at,seen[M],marked[L],stamp;
thread_local int addCount;
thread_local int zeroes[M],frozen[L],stamp2;
void drop(int x,int d){
 int &val=amount[x];assert(val>=d);val-=d;
 if(!val)for(int y:ball[x])if(zeroes[y]>=0){++zeroes[y];single[y]^=x;}
}
int pairs(int left,int total){
 fill_n(zeroes,M,-1);fill_n(single,M,0);
 for(int y:rows){
  int n=0;
  for(int x:options[y])if(!amount[x]){n++;single[y]^=x;}
  assert(n>0);zeroes[y]=n;
 }
 for(int y:rows)if(zeroes[y]==1){
  int x=single[y];
  int extra=INF;
  for(int v:options[y])if(v!=x)extra=min(extra,amount[v]);
  ++stamp2;
  for(int v:conflict[x])frozen[v]=stamp2;
  int best=0,bst=-1;
  for(int v:conflict[x])if(v!=x && !amount[v])for(int z:ball[v]){
   if(zeroes[z]<=0||find(ball[x].begin(),ball[x].end(),z)!=ball[x].end())continue;
   int gain=extra;
   for(int a:options[z])if(frozen[a]!=stamp2){gain=min(gain,amount[a]);if(!gain)break;}
   if(gain>best){best=gain;bst=z;}
  }
  if(!best)continue;
  total+=best;++addCount;
  if(total>left)return total;
  for(int v:options[y])if(v!=x)drop(v,best);
  for(int v:options[bst])if(frozen[v]!=stamp2)drop(v,best);
 }
 return total;
}
void explain(int y,int cut){
 if(seen[y]==stamp)return;
 seen[y]=stamp;
 for(int x:options[y]){
  if(x==taken[y])continue;
  if(amount[x]>=cut){
   if(marked[x]!=stamp){marked[x]=stamp;core.push_back(x);}
  }else{
   assert(why[x]);
   explain(why[x]-1,cut);
  }
 }
}
int prove(int cut){
 stamp++;at=0;
 fill_n(why,L,0);
 fill_n(live,M,-1);
 for(int y:rows){
  int count=0,v=0;
  for(int x:options[y])if(amount[x]<cut)count++,v^=x;
  taken[y]=-1;
  live[y]=count;single[y]=v;
  if(count<=1)pivot[at++]=y;
 }
 while(at){
  int y=pivot[--at];
  if(live[y]<0)continue;
  if(live[y]==0){
   core.clear();explain(y,cut);
   if(core.empty())return INF;
   int delta=INF;
   for(int x:core)delta=min(delta,amount[x]);
   assert(delta>=cut);
   for(int x:core)amount[x]-=delta;
   return delta;
  }
  assert(live[y]==1);
  int x=taken[y]=single[y];
  assert(!why[x] && amount[x]<cut);
  for(int z:ball[x])live[z]=-1;
  for(int a:conflict[x])if(amount[a]<cut && !why[a]){
   why[a]=y+1;
   for(int z:ball[a])if(live[z]>0){
    single[z]^=a;
    if(--live[z]==1)pivot[at++]=z;
   }
  }
 }
 return 0;
}
int evaluate(int left){
 vector<pair<int,int>> order;
 order.reserve(rows.size());
 for(int y:rows){
  int m=INF;
  for(int x:options[y])m=min(m,amount[x]);
  if(m)order.emplace_back(-m,y);
 }
 stable_sort(order.begin(),order.end(),[](auto a,auto b){return a.first<b.first;});
 int total=0;addCount=0;
 for(auto [m,y]:order){
  int a=INF;
  for(int x:options[y])a=min(a,amount[x]);
  total+=a;
  if(total>left)return total;
  for(int x:options[y])amount[x]-=a;
 }
 total=pairs(left,total);
 if(total>left)return total;
#ifdef PROBE
 addCount=0;
#endif
#ifndef PROBE
 return total;
#endif
 for(int cut:{1000000,250000,65000}){
  while(addCount<60){
   int a=prove(cut);
   if(!a)break;
   ++addCount;total+=a;
   if(total>left)return total;
  }
 }
 return total;
}
Events toggles[L];
vector<int> allVars,allRows;
void init(const char* file){
 for(int x=0;x<N;x++){
  ball[x]=outputs[x];if(wt(x)<=5&&wt(x)!=1&&x!=5&&x!=11&&x!=23&&x!=rev(5,13)&&x!=rev(11,13)&&x!=rev(23,13))allVars.push_back(x);
 }
 for(int y=0;y<M;y++){
  parents[y]=::parents[y];parents[y].push_back(N+y);
  ball[N+y].push_back(y);
  if(wt(y)<=4){allRows.push_back(y);allVars.push_back(N+y);}
 }
 for(int x=0;x<L;x++){
  for(int i:ball[x])conflict[x].insert(conflict[x].end(),parents[i].begin(),parents[i].end());
  auto& c=conflict[x];sort(c.begin(),c.end());c.erase(unique(c.begin(),c.end()),c.end());
 }
 ifstream in(file);
 int n;in>>n;assert(in && n<=NB*64);
 for(int j=0;j<n;j++){
   int w,c;in>>w>>c;assert(w==weight[j]);
   for(int k=0;k<c;k++){
    int y;in>>y;assert(in && 0<=y && y<M);
    for(int x:parents[y])toggles[x].v[j/64]^=1ull<<(j%64);
   }
 }
 for(int x=0;x<N;x++)assert(memcmp(&toggles[x],&incs[x],sizeof(Events))==0);
 for(int j=0;j<K;j++)assert(memcmp(&toggles[N+columns[j]],&incs[N+j],sizeof(Events))==0);
}
thread_local int chosen[320];
int bound(int left,int h,const Events& prev,int d){
 bool used[M]{};
 for(int j=0;j<d;j++){
   int x=chosen[j];if(x>=N)x=N+columns[x-N];
   for(int y:ball[x]){assert(!used[y]);used[y]=true;}
 }
 rows.clear();fill_n(amount,L,INF);
 for(int y:allRows)if(!used[y]){rows.push_back(y);options[y].clear();}
 for(int x:allVars){
   bool bad=false;
   for(int y:ball[x])if(used[y]){bad=true;break;}
   if(bad)continue;
   int f=x>=N?price[x-N]-(h>0 && wt(x-N)<=3?reserveFee:0):cost[x];
   int extra=0;
   for(int k=0;k<NB;k++){
     auto r=prev.v[k]&toggles[x].v[k];
     for(;r;r&=r-1)extra+=weight[64*k+__builtin_ctzll(r)];
   }
   // A single future event on each currently odd row costs the entire multiplier.
   if(f+extra>left)continue;
   amount[x]=f+extra/2;
   for(int y:ball[x])if(wt(y)<=4)options[y].push_back(x);
 }
 for(int y:rows)if(options[y].empty())return INF;
 return evaluate(left);
}
}
// Residual graph of unsatisfied weight-two outputs. A 1-deletion from a
// 3-parent removes one entry of a multiset of three labels in 0..10.
using U64=uint64_t;
int sizeL[2048],alphaL[2048];
unsigned info[2048],own[N+K],oddPart[M],lpPart[M];int countPart[M],usedEdges[N+K];
int tab[56][7][12][6][12][4];
const unsigned mask11=2047;
inline int pc(unsigned v){return __builtin_popcount(v);}
inline int local(int E,unsigned A,int rem){
 unsigned R=A>>11,D=A&2047;
 return tab[E][alphaL[R]][sizeL[R]][pc(D)/2][pc(D&~R)][rem];
}
void init_graph(){
 for(unsigned s=1;s<=2047;++s){
  sizeL[s]=pc(s);int best=0;
  for(unsigned j=0;j<11;j++)if(s>>j&1){++best;++j;}
  alphaL[s]=best;
 }
 vector<int> nl,lp;
 for(int y=0;y<M;y++)if(wt(y)==2){
  int i=__builtin_ctz(y),j=30-__builtin_clz(y);
  assert(i<=j && j<11);
  if(i==j){lpPart[y]=1u<<i;lp.push_back(price[y]);}
  else{countPart[y]=1;oddPart[y]=(1u<<i)|(1u<<j);nl.push_back(price[y]);}
 }
 assert(nl.size()==55&&lp.size()==11);
 sort(nl.begin(),nl.end());sort(lp.begin(),lp.end());
 for(int x=0;x<N+K;x++){
  auto take=[&](int y){own[x]^=(lpPart[y]<<11)|oddPart[y];usedEdges[x]+=countPart[y];};
  if(x<N){for(int y:outputs[x])take(y);}else take(columns[x-N]);
 }
 for(int E=0;E<=55;++E)for(int a=0;a<=6;++a)for(int R=a;R<=11;++R)
 for(int g=0;g<=5;++g)for(int m=0;m<=2*g;++m){
  long long best[4]={1000000000,1000000000,1000000000,1000000000};
  long long sum=0;
  for(int h=0;h<=E;h++){
    if(h)sum+=nl[h-1];
    if(h>17)break;
    if(h+g<m)continue;
    int c=min(R,E-h);c-=(c+h-E+300)%3;
    if(c<0 || c+h<g)continue;
    int r=max(0,R-c-a);
    long long fee=sum;
    for(int j=0;j<r;j++)fee+=lp[j];
    for(int j=0;j<4;j++)best[j]=min(best[j],fee-1LL*reserveFee*min(h+r,j));
  }
  for(int j=0;j<4;j++)tab[E][a][R][g][m][j]=best[j];
 }
 assert(reserveFee==9000000&&nl[0]>=10000000&&margin==144462660);
}
thread_local long long cuts;



unsigned freePure[N+K];bool isPairHole[N+K];
int minPair=1000000000;
void precomputePure(){
 for(int i=0;i<N+K;i++)if(i>=N || wt(i)<=4){
    for(int j=0;j<=10;j++){
       int x=7<<j;
       bool safe=true;
       for(int y:outputs[x]){
          if(i<N ? binary_search(outputs[i].begin(),outputs[i].end(),y) : columns[i-N]==y){safe=false;break;}
       }
       if(safe)freePure[i]|=1u<<j;
    }
    isPairHole[i]=i>=N&&wt(columns[i-N])==2;
    if(isPairHole[i])minPair=min(minPair,(int)price[columns[i-N]]);
 }
 assert(minPair==10678568);
}
#include "../../../joint589/joint.inc"
#include "order.inc"
struct Stat { long long force,filter,moves;int extra,rows,one,two,full;long long cuts;int residual;int all,pot,price; long long hard,leaf,live; long long nodes;};
thread_local Stat now;
thread_local long long fuel;
thread_local int part;
int freq=0;
#include "../../../frontier589/priced.inc"
#include "../../fusion.inc"
#include "../../pairing.inc"
#ifndef SLOT_LIMIT
#define SLOT_LIMIT 5
#endif
#include "woven.inc"
bool visit(__m256i qm,__m256i avail,__m256i pm,unsigned long long parity,trit::S ts,const Table& s,const Table& restrictor,int left,int holes,const Events& prev,int dep,int E,unsigned A,unsigned pure,int need) {
 if(!fuel)return false;
 --fuel;++now.nodes;
 int retained=0,absolute=holes;
 if(A||E){
   unsigned R=A>>11,D=A&2047;
   int g=pc(D)/2,r=sizeL[R];
   int lower=tab[E][alphaL[R&pure]][r][g][pc(D&~R)][holes];
   retained=lower;
   if(lower>left){++now.cuts;return true;}
   if(!need){
      int c=min(E,r);c-=(c+60-E)%3;
      unsigned even=R&~D;
      if(lower>0 || g+pc(even)>c+alphaL[even&pure])need=1;
   }
   if(need>E+r){++now.hard;return true;}
 }else if(need){++now.hard;return true;}
 if(E<=6){
   unsigned loop=A>>11,od=A&2047;
   int t=(max(0,trit::gap(ts))+2)/3;
   budget::Rec a=budget::lut[E][alphaL[loop&pure]][sizeL[loop]][pc(od)/2][pc(od&~loop)][t][min(need,3)];
   if(a.pairs==255){++now.hard;return true;}
   need=max(need,int(a.pairs));absolute=max({absolute,int(a.all),need});
 }else absolute=max(absolute,need);
 absolute=max(absolute,need+press::lower(qm,pm,avail,E,sizeL[A>>11],need,ts));
 int spare=left-minPair*need-reserveFee*(absolute-holes-need);
 if(spare<0){++now.hard;return true;}
 int cash=min(spare,left-retained);
 if(!E&&trit::gap(ts)>0){
    int limit=left+reserveFee*holes-minPair*need;
    int Q=trit::lb[ts.p][trit::code(ts)];
    if(Q>limit){++trit::specific;++now.hard;return true;}
    cash=min(cash,limit-Q);
 }
 Table open;
 unsigned un[10];int v0=2*(need>0)+(absolute>need);
 int j=choose_path(s,restrictor,affordable[4*(spare/stride)+v0],affordable[4*(spare/(stride*RATIO))+v0],open,spare,un,affordable[4*(cash/stride)],affordable[4*(cash/(stride*RATIO))],cash<spare);
 if(j==-2)return true;
 if(j>=0){
    int qual=!E && left+reserveFee*holes-minPair*need<reserveFee;
    int r=pairm::pivot(parity|(qual?(U64(ts.a|ts.b)<<45):0),qual?(U64(ts.b)<<45):0,s,restrictor,affordable[4*(spare/stride)+v0],open,j);
    if(r==-2){++unitx;return true;}
    if(r>=0){j=r;++transit;}
 }
 if(j<0){
    if(holes)return true;
    if(!joint::full(dep)){++now.full;return true;}
    ++now.leaf;
    int v=look::bound(left,holes,prev,dep);
    if(now.leaf<=1){
       #pragma omp critical
       {cout<<"WIT "<<part<<" "<<left<<" "<<v;for(int k=0;k<dep;k++){int x=look::chosen[k];cout<<" "<<(x>=N?N+columns[x-N]:x);}cout<<endl;}
    }
    if(v<=left){
     ++now.live;
     #pragma omp critical
     {cout<<"CAND "<<part<<" "<<left<<" "<<v<<" labels";for(int k=0;k<dep;k++){int x=look::chosen[k];cout<<" "<<(x>=N?N+columns[x-N]:x);}cout<<endl;}
     return false;
    }
    return true;
 }
#include "../../../recent589/unit.inc"
 if(freq && dep==freq && look::bound(left,holes,prev,dep)>left){++now.hard;return true;}
 for(unsigned bits=open.options[j]&0x7fff;bits;bits=(j>=320?0:bits&(bits-1))){
   Edge e=j>=320 ? pairm::opts[j-320][__builtin_ctz(bits)] : edges[j][__builtin_ctz(bits)];
   int discount=e.code>=N&&holes>0;
   int fee=e.fee-discount*reserveFee;
   if(fee>left)continue;
   Events next;fee+=use(next,prev,e.code);if(fee>(e.code<N?cash:left))continue;
   const Table& yes=joint::accept(e.code);
   look::chosen[dep]=e.code;
   if(!visit(_mm256_xor_si256(qm,press::cross[e.code]),_mm256_sub_epi16(avail,press::caps[e.code]),press::advance(pm,e.code),parity^pairm::delta[e.code],trit::take(ts,trit::delta[e.code]),open,yes,left-fee,holes-discount,next,dep+1,E-usedEdges[e.code],A^own[e.code],pure&freePure[e.code],need-(need&&isPairHole[e.code])))return false;
 }
 return true;
}

int main(int argc,char**argv){
 target=atoi(argv[1]);setup();
 Table rootTable=prepare();init_events(argv[2]);
 for(int h=0;h<2;h++)for(int j=0;j<K;j++)for(int k=0;k<15;k++){
   int c=edges[j][k].fee-(h && k==14?reserveFee:0);
   int x=edges[j][k].code;
   int deg=1;
   if(x<N){
     deg=0;
     for(int y:outputs[x])if(wt(y)<=3)deg++;
     if(deg<=0)abort();
   }
   for(int a=0;a<4;a++)if( c/deg < thresholds[a] )under[h][a].options[j]|=1u<<k;
   if(c<=CUT)small[h].options[j]|=1u<<k;
 }
 partition(rootTable,margin-reserveFee*target,1,target);
 sort(pieces.begin(),pieces.end(),[](const Piece& a,const Piece& b){
    if(a.money!=b.money)return a.money<b.money;
    return a.choice<b.choice;
 });
 assert(argc>=5);look::init(argv[2]);init_graph();trit::init();trit::prices();budget::init();pairm::init(rootTable);press::init();precomputePure();joint::init();
 long long cap=atoll(argv[3]);freq=atoi(argv[4]);

 int first=0,last=0,step=1;
 ifstream jobs(argv[5]);
 jobs>>last;
 assert(last>0 && last<=(int)pieces.size());
 vector<int> task(last),need(last); vector<long long> fuelPer(last);
 for(int i=0;i<last;++i){jobs>>task[i]>>fuelPer[i]>>need[i];assert(jobs&&task[i]>=0&&task[i]<(int)pieces.size());}
  cout<<"target "<<target<<" margin "<<margin<<" assignments "<<pieces.size()<<" first "<<first<<" stop "<<last<<" step "<<step<<" cap "<<cap<<" depth "<<freq<<endl;
 int total=0,done=0,overspent=0,root=0,open=0,unused=0;long long leaves=0,live=0;
 long long nodes=0,hard=0;
 double start=omp_get_wtime();
 const int block=400;
 for(int a=first;a<last;a+=block*step){
   int b=min(last,a+block*step),cnt=(b-a+step-1)/step;
   vector<Stat> result(cnt);
   #pragma omp parallel for schedule(dynamic,1)
   for(int r=0;r<cnt;r++){
     int i=task[a+r];
     part=i;auto p=pieces[i];Table t=rootTable; Events init=incs[0];
     __m256i avail=press::initial;int E=55;unsigned A=2047u<<11,pure=2047;int d=1;look::chosen[0]=0;
     for(int j=0;j<12;j++)if(t.options[j+1]){
       int x=p.choice[j];if(x==N)x+=j+1;
       look::chosen[d++]=x;avail=_mm256_sub_epi16(avail,press::caps[x]);E-=usedEdges[x];A^=own[x];pure&=freePure[x];
       Events next;p.money-=use(next,init,x);init=next;
       for(int u=0;u<C;u++)t.options[u]&=compatible[x].options[u];
     }
     trit::specific=unitx=stoprain=transit=0;now={};fuel=fuelPer[a+r];now.price=p.money;
     now.all=1;now.residual=local(E,A,p.h);
     // The template has to be applied only after generating the same prefix IDs.
     assert(p.choice[0]!=N && p.choice[11]!=N);
     for(int j=13;j<K;j++) {
        int y=columns[j];
        if(y==3 || y==3072 || y==7 || y==3584)t.options[j]&=~0x4000;
     }

     // Before DFS, require a second distinct weight-3 blocker.
     bool used[M]={};int extra=0;
     for(int q=1;q<d;q++)if(look::chosen[q]<N) {
       int x=look::chosen[q];assert(wt(x)==2);
       for(int y:outputs[x])used[y]=true;
     }
     for(int x=0;x<N;++x)if(wt(x)==2&&x!=5&&x!=rev(5,13)){
       int rows[4];int n=0;bool blocked=false;
       for(int y:outputs[x]){blocked|=used[y]; if(wt(y)==2)rows[n++]=y;}
       if(blocked)continue;
       assert(n>=2);
       if(n!=2)continue;
       for(int j=13;j<K;++j)if(columns[j]==rows[0]||columns[j]==rows[1]){
         if(t.options[j]&0x4000)extra++;
         t.options[j]&=~0x4000;
         int y=columns[j]==rows[0]?rows[1]:rows[0];
         for(int b=0;b<14;b++){
           int z=edges[j][b].code;
           if(binary_search(outputs[z].begin(),outputs[z].end(),y))t.options[j]&=~(1u<<b);
         }
       }
     }
     now.extra=extra;
     joint::start(t,d);now.rows=joint::checked;now.one=joint::unary;now.two=joint::binary;
     if(p.money>=0){
      int v=look::bound(p.money,p.h,init,d);
      now.pot=v;
      if(v<=p.money)now.all=visit(press::start,avail,press::root,pairm::base0,trit::root,t,t,p.money,p.h,init,d,E,A,pure,need[a+r]);
     }
     now.force=unitx;now.filter=stoprain;now.moves=trit::specific;result[r]=now;
   }
   for(int r=0;r<cnt;r++){
     Stat val=result[r];total++;done+=val.all;
     overspent+=val.price<0;root+=val.price>=0&&val.pot>val.price;
     leaves+=val.leaf;live+=val.live;nodes+=val.nodes;hard+=val.hard;
     if(!val.all)open++;
     cout<<"case "<<task[a+r]<<" "<<val.price<<" "<<val.pot<<" "<<val.nodes<<" "<<val.hard<<" "<<val.leaf<<" "<<val.live<<" "<<val.cuts<<" "<<val.residual<<" "<<val.extra<<" "<<val.rows<<" "<<val.one<<" "<<val.two<<" "<<val.full<<" "<<val.all<<" "<<val.force<<" "<<val.filter<<" "<<val.moves<<"\n";
   }
   cout<<"stats "<<total<<" done "<<done<<" over "<<overspent<<" root "<<root<<" nodes "<<nodes<<" deep "<<hard<<" leaves "<<leaves<<" live "<<live<<" open "<<open<<" seconds "<<omp_get_wtime()-start<<endl;
 }
 assert(done+open==total);
 cout<<(!open&&first==0&&last==(int)pieces.size()&&step==1?"FULL ":"PART ")<<done<<" of "<<total<<endl;
}

