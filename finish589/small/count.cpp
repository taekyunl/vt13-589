// Independent exact-cover search. Build every ball by deleting characters.
// Mixed, pure, and all-distinct parent choices are encoded by their actual words.
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
using U=unsigned __int128;
using T=bitset<286>;
using B=bitset<4096>;
int w(int x){return __builtin_popcount(x);}
B ball(int x){
 B b;string s=bitset<13>(x).to_string();
 for(int i=0;i<13;++i)b[stoi(s.substr(0,i)+s.substr(i+1),nullptr,2)]=1;
 return b;
}
vector<int> singles,triples,pairs_;
T possible[66],conflicts[286];B outputs[286];U pairMask[286];
int oddMask[66],loopMask[66],indep[2048],pos[4096],fees[4096];
int lo(U x){if((uint64_t)x)return __builtin_ctzll((uint64_t)x);return 64+__builtin_ctzll((uint64_t)(x>>64));}
int pop(U x){return __builtin_popcountll(x)+__builtin_popcountll(x>>64);}
void initialize(){
 int m;cin>>m;assert(m==144462660);
 for(int y=0;y<4096;++y){
   cin>>fees[y];assert(cin&&fees[y]>=0);
   if(w(y)==2)pairs_.push_back(y);
 }
 sort(pairs_.begin(),pairs_.end(),[](int a,int b){return pair(fees[a],a)<pair(fees[b],b);});
 for(int j=0;j<66;j++){
   int y=pairs_[j];pos[y]=j;
   vector<int>a;
   for(int u=0;u<12;++u)if(y>>u&1)a.push_back(u-(int)a.size());
   if(a[0]==a[1])loopMask[j]=1<<a[0];
   else oddMask[j]=(1<<a[0])|(1<<a[1]);
 }
 for(int i=1;i<2048;i++)indep[i]=max(indep[i/2],(i&1)+indep[i/4]);
 for(int x=8191;x>=0;x--)if(w(x)==3&&x!=11&&x!=6656)triples.push_back(x);
 assert(triples.size()==284);
 for(int i=0;i<284;i++){
    outputs[i]=ball(triples[i]);
    for(int j=0;j<66;j++)if(outputs[i][pairs_[j]]){possible[j].set(i);pairMask[i]|=U(1)<<j;}
    assert(pairMask[i]);
 }
 for(int i=0;i<284;i++)for(int k=0;k<284;k++)if((outputs[i]&outputs[k]).any())conflicts[i].set(k);
}
struct Graph{int E=0,D=0,R=0;
 void flip(int j){R^=loopMask[j];D^=oddMask[j];E-=!!oddMask[j];}
 bool valid()const{
   int r=w(R),g=w(D)/2;
   int c=min(r,E);c-=(c+60-E)%3;
   int even=R&~D;
   return c>=g && r-c<=indep[R] && w(D&~R)<=g && w(even)-indep[even]<=c-g;
 }
};
thread_local long long nodes,pruned;
thread_local int ans[66],len;
bool cover(U mask,const T& active, Graph g,int dep,int k){
 ++nodes;
 if(!mask){len=dep;return true;}
 
 int n=100,r=-1;T choices;
 for(U k=mask;k;k&=k-1){
   int j=lo(k);auto t=active&possible[j];int v=t.count();
   if(!v&&!k)return false;
   if(v<n){n=v;choices=t;r=j;}
 }
 for(size_t u=choices._Find_first();u<284;u=choices._Find_next(u)){
    auto z=pairMask[u];assert((mask&z)==z);
    Graph h=g;
    for(U k=z;k;k&=k-1)h.flip(lo(k));
    ans[dep]=triples[u];
    if(cover(mask^z,active&~conflicts[u],h,dep+1,k))return true;
 }
 if(k){
    g.flip(r);ans[dep]=8192+pairs_[r];
    if(cover(mask^(U(1)<<r),active&~possible[r],g,dep+1,k-1))return true;
 }
 return false;
}
int main(int argc,char**argv){
 initialize();ifstream in(argv[1]);assert(in);
 string l;vector<vector<int>> cases;
 while(getline(in,l)){istringstream s(l);vector<int>v;int n;while(s>>n)v.push_back(n);cases.push_back(v);}
 assert(cases.size()==28759);
 vector<string> out(cases.size());
 #pragma omp parallel for schedule(dynamic,1)
 for(int u=0;u<(int)cases.size();u++){
   auto v=cases[u];B fixed;for(int i=1;i<(int)v.size();i++){auto b=ball(v[i]);assert((fixed&b).none());fixed|=b;}
   U mask=0;T active;
   for(int i=0;i<284;i++)if((outputs[i]&fixed).none())active.set(i);
   Graph g;
   for(int j=0;j<66;j++)if(!fixed[pairs_[j]]){
     mask|=U(1)<<j;g.D^=oddMask[j];g.R^=loopMask[j];g.E+=!!oddMask[j];
   }
   ostringstream o;o<<v[0];
   int k=0;nodes=0;
   while(!cover(mask,active,g,0,k)){k++;assert(k<=6);}
   o<<" "<<k<<" "<<nodes;
   for(int i=0;i<len;i++)o<<" "<<ans[i];
   out[u]=o.str();
 }
 for(auto&l:out)cout<<l<<"\n";
}
