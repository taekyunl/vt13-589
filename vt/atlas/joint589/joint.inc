// X2 alternatives. Only 78 received rows for weights one and two.
namespace joint {
using Mask=__uint128_t;
struct Plan {Mask rows;unsigned keep;};
vector<Plan> plans[11];
vector<int> xs;
int pos[M],id[N+K];
vector<int> act;
Mask both[N],two[N+K],domain;
vector<pair<int,unsigned>> sites[N+K];
int pc(Mask m){return __builtin_popcountll(m)+__builtin_popcountll(m>>64);}
int flags(int x){return (x==3)+2*(x==6144);}
void generate(int j,int n,Mask b,unsigned f){
 assert(n<=9);
 if(n>=6)plans[n].push_back({b&domain,f});
 for(int i=j;i<(int)xs.size();i++){
    int x=xs[i];if(!(b&both[x]))generate(i+1,n+1,b|both[x],f|flags(x));
 }
}
void init(){
 int j=0;for(int k:{2,1})for(int y=0;y<M;y++)if(wt(y)==k)pos[y]=j++;
 assert(j==78);domain=(Mask(1)<<66)-1;
 for(int x=0;x<N;x++){
   if(wt(x)==2&&x!=5&&x!=rev(5,13)){
    xs.push_back(x);for(int y:outputs[x])both[x]|=Mask(1)<<pos[y];
   }
   if(wt(x)==3&&x!=11&&x!=rev(11,13)){
    for(int y:outputs[x])if(wt(y)==2)two[x]|=Mask(1)<<pos[y];
    id[x]=1+act.size();act.push_back(x);
   }
 }
 for(int j=13;j<K;j++)if(wt(columns[j])==2){
   int x=N+j;id[x]=1+act.size();act.push_back(x);
   two[x]=Mask(1)<<pos[columns[j]];
 }
 for(int j=13;j<K;j++)for(int b=0;b<=14;b++){
   int x=edges[j][b].code;if(id[x])sites[x].push_back({j,1u<<b});
 }
 generate(0,0,0,0);
 assert(plans[7].size()==171939&&plans[8].size()==16560&&plans[9].size()==105);
}
thread_local Table masks[356];
thread_local bool changed[356],banned[356];
thread_local int firstDepth,checked,unary,binary,na;
thread_local Mask A;
thread_local unsigned keep;
void ban(Table&t,int z){for(auto [j,b]:sites[z])t.options[j]&=~b;}
void block(int x,int y){
 int q=id[x];
 if(!changed[q]){changed[q]=true;masks[q]=compatible[x];}
 ban(masks[q],y);
}
void start(Table&t,int d){
 A=0;na=0;keep=0;checked=unary=binary=0;firstDepth=d;
 fill_n(changed,356,false);fill_n(banned,356,false);
 for(int i=1;i<d;i++){
   int x=look::chosen[i];if(x>=N)continue;
   A|=both[x];keep|=flags(x);na++;
 }
 assert(na>=5&&na<=8);
 vector<int> legal;for(int z:act)if(!(two[z]&A))legal.push_back(z);
 for(int k=na+1;k<=9;k++){
  int gain=k-na;
  for(auto &p:plans[k]){
    if((p.keep&keep)!=keep)continue;
    Mask Y=p.rows&~A;
    int m=pc(Y),slack=m-gain-1;
    assert(slack>=0);
    // One chosen X3 can merge at most three rows into a single blocker.
    // Each lost output spends one unit. A pair can spend at most four.
    if(slack>=4)continue;
    ++checked;
    vector<pair<int,int>> events;
    for(int z:legal){
      int a=pc(two[z]&Y)-(z<N);
      if(a<=0)continue;
      if(a>slack){
        if(!banned[id[z]]){++unary;banned[id[z]]=true;ban(t,z);}
        continue;
      }
      for(auto [x,b]:events)if(a+b>slack&&!(two[x]&two[z])){
        block(x,z);block(z,x);++binary;
      }
      events.push_back({z,a});
    }
  }
 }
}
inline const Table& accept(int x){return changed[id[x]]?masks[id[x]]:compatible[x];}
// Higher-order rows use the same actual X3 set for every alternative.
bool full(int d){
 vector<Mask> Z;
 for(int j=firstDepth;j<d;j++){
   int x=look::chosen[j];if(x<N&&wt(x)==3)Z.push_back(two[x]);
 }
 for(int k=na+1;k<=9;k++)for(auto &p:plans[k]){
   if((p.keep&keep)!=keep)continue;
   int hit=0;
   for(auto b:Z)if(b&p.rows)if(++hit>k-na)break;
   if(hit<=k-na)return false;
 }
 return true;
}
}

