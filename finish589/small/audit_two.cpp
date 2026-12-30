#include <algorithm>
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
void setup(){
 for(int y=0;y<M;y++){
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
constexpr int C = 320;
constexpr int stride = 65536;
constexpr uint16_t ACTIVE = 0x8000;
struct alignas(64) Table {
  uint16_t options[C];
};
struct Edge { int code; int fee; };
Edge edges[K][15];
int margin;
Table compatible[N+K]; // one table per input or hole
vector<Table> affordable;
struct Piece { Table state; int money; };
vector<Piece> pieces;

Table prepare() {
  stable_sort(columns.begin(),columns.end(),[](int y,int z){return wt(y)!=wt(z)?wt(y)<wt(z):y>z;});
  Table root{};
  for (int j=0; j<K; ++j) {
    int y=columns[j];
    assert(wt(y)==(j<1 ? 0 : j<13 ? 1 : j<79 ? 2 : 3));
    root.options[j]=ACTIVE;
    for (int k=0;k<14;k++) {
      int x=parents[y][k];
      assert(wt(x)<=4);
      edges[j][k]={x,0};
      const int bad[] = {5,11,23,5120,6656,7424};
      if(find(begin(bad),end(bad),x)==end(bad))root.options[j]|=uint16_t(1u<<k);
    }
    edges[j][14]={N+j,1};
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
  affordable.resize(2);
  for(int j=0;j<K;j++){
    affordable[0].options[j]=0xbfff;
    affordable[1].options[j]=0xffff;
  }
  return root;
}
// Pick the fewest options by unsigned minimum of popcount(row)-1.
// Zero rows wrap to 65535 and are never selected.
inline int select_row(const Table& s, const Table& filter, Table& kept) {
#if defined(SCALAR)
  int best=16,pos=-1;
  for(int j=0;j<C;j++) {
    auto m=kept.options[j]=s.options[j]&filter.options[j];
    if(m && __builtin_popcount(m)-1<best)best=__builtin_popcount(m)-1,pos=j;
  }
  return pos;
#else
  __m512i scores[10],low=_mm512_set1_epi16(-1);
  for(int j=0;j<10;j++) {
    auto m=_mm512_and_si512(_mm512_load_si512(s.options+32*j),_mm512_load_si512(filter.options+32*j));
    _mm512_store_si512(kept.options+32*j,m);
    auto count=_mm512_popcnt_epi16(m);
    scores[j]=_mm512_sub_epi16(count,_mm512_set1_epi16(1));
    low=_mm512_min_epu16(low,scores[j]);
  }
  auto half=_mm256_min_epu16(_mm512_extracti32x8_epi32(low,1),_mm512_castsi512_si256(low));
  auto part=_mm_min_epu16(_mm256_castsi256_si128(half),_mm256_extracti128_si256(half,1));
  const unsigned best=_mm_extract_epi16(_mm_minpos_epu16(part),0);
  if(best==65535)return -1;
  for(int j=0;j<10;j++) {
    unsigned test=_mm512_cmpeq_epi16_mask(scores[j],_mm512_set1_epi16(best));
    if(test)return 32*j+__builtin_ctz(test);
  }
  abort();
#endif
}

thread_local int path[K];
thread_local uint64_t sols;
struct Job {Table state; int b; array<int,4> choices;};
vector<Job> jobs;
template<bool split>
uint64_t walk(const Table& s,int left,int t) {
  if constexpr(split) {
    if(t==4){jobs.push_back({s,left,{path[0],path[1],path[2],path[3]}});return 0;}
  }
  Table open;
  int j=select_row(s,affordable[left>0],open);
  if(j<0){
    ++sols;
    #pragma omp critical
    {cout<<"core";for(int i=0;i<t;i++)cout<<" "<<path[i];cout<<endl;}
    return 1;
  }
  uint64_t count=1;
  for(unsigned bits=open.options[j]&0x7fff;bits;bits&=bits-1) {
    Edge e=edges[j][__builtin_ctz(bits)];
    assert(left>=e.fee);
    Table child;
    for(int i=0;i<C;i++)child.options[i]=open.options[i]&compatible[e.code].options[i];
    path[t]=e.code<N?e.code:N+columns[e.code-N];
    count+=walk<split>(child,left-e.fee,t+1);
  }
  return count;
}
int main(){
 setup();
 Table root=prepare();
 path[0]=0;
 for(int j=0;j<C;j++)root.options[j]&=compatible[0].options[j];
 uint64_t total=walk<true>(root,2,1),acc=sols;
 int done=0;
 cout<<"jobs "<<jobs.size()<<" normalized 1"<<endl;
 double t0=omp_get_wtime();
 #pragma omp parallel for schedule(dynamic,1) reduction(+:total,acc)
 for(int i=0;i<(int)jobs.size();i++){
    auto& a=jobs[i]; copy_n(a.choices.begin(),4,path);
    sols=0;total+=walk<false>(a.state,a.b,4);acc+=sols;
    #pragma omp critical
    {if(++done%100==0)cout<<"done "<<done<<" elapsed "<<omp_get_wtime()-t0<<endl;}
 }
 cout<<"total "<<total<<" cores "<<acc<<" seconds "<<omp_get_wtime()-t0<<endl;
}
