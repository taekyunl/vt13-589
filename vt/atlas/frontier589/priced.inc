// Use after init_graph and before DFS. State covers all undecided Y3 rows.
namespace trit {
constexpr unsigned U=1023;
struct S {unsigned a,b;int p;};
S delta[N+K],root;
inline S take(S x,S y){
 unsigned m=~(x.a|x.b),n=~(y.a|y.b);
 return {(x.a&n)|(x.b&y.a)|(m&y.b),(x.b&n)|(x.a&y.b)|(m&y.a),x.p-y.p};
}
inline int gap(S x){return __builtin_popcount(x.a)+2*__builtin_popcount(x.b)-x.p;}
inline S add(S x,S y){return take(x,{y.b,y.a,-y.p});}
inline S tag(int y){
 int a[3],m=0;
 for(int j=0;j<12;j++)if(y>>j&1){a[m]=j-m;++m;}
 assert(m==3);
 unsigned i=1u<<a[0],j=1u<<a[1],k=1u<<a[2];
 if(i==k)return {i,0,1};
 if(i==j)return {k,i,0};
 if(j==k)return {i,k,0};
 return {0,i|j|k,0};
}
void init(){
 root={};
 for(int j=0;j<K;j++)if(wt(columns[j])==3){
   S q=tag(columns[j]);root=add(root,q);delta[N+j]=q;
 }
 assert(root.a==U&&root.b==0&&root.p==10);
 for(int x=0;x<N;x++){
   S z{};int e=0,r=0;
   for(int y:outputs[x]){
     if(wt(y)==3)z=add(z,tag(y));
     if(wt(y)==2){if(y==3*(y&-y))r++;else e++;}
   }
   delta[x]=z;
   if(wt(x)==4)assert(gap(z)==0);
   if(wt(x)==3)assert(gap(z)<=3*(e+r)&&gap(z)<=6*e);
 }
 for(int j=0;j<K;j++)if(wt(columns[j])==3)assert(price[columns[j]]>=reserveFee&&gap(delta[N+j])<=6);
}
#include "residue.inc"
inline bool fail(S state,int E,unsigned A,int spare,int holes,int need){
 if(E>=7)return false;
 int bound=3*min(2*E,E+__builtin_popcount(A>>11)-need);
 int x=gap(state)-bound-6*max(0,holes-need);
 if(x>0 && ((x+5)/6)*reserveFee>spare)return true;
 if(!E && gap(state)>0 && lb[state.p][code(state)]>spare+reserveFee*max(0,holes-need)){++specific;return true;}
 return false;
}
}
