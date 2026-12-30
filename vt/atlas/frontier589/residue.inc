constexpr int STATES=59049;
int trits[1024],lb[11][STATES];
inline int code(S x){return trits[x.a]+2*trits[x.b];}
thread_local long long specific;
void prices(){
 int m=1;
 for(int j=0;j<10;j++){
   for(int x=0;x<(1<<j);x++)trits[x+(1<<j)]=trits[x]+m;
   m*=3;
 }
 vector<S> shift;vector<int> fee;
 for(int i=13;i<K;i++)if(wt(columns[i])==3&&!delta[N+i].p){
    shift.push_back(delta[N+i]);fee.push_back(price[columns[i]]);
 }
 assert(shift.size()==210);
 vector<int> sizes(STATES);
 vector<unsigned short> advance(STATES*210);
 for(unsigned a=0;a<=1023;a++)for(unsigned b=0;b<=1023;b++)if(!(a&b)){
   S v{a,b,0};int i=code(v);sizes[i]=gap(v);
   for(int j=0;j<210;j++)advance[i*210+j]=code(add(v,shift[j]));
 }
 // Nonnegative shortest path from all signatures absorbed by pure rows.
 #pragma omp parallel for schedule(dynamic,1)
 for(int p=0;p<=10;p++){
   int* d=lb[p];
   priority_queue<pair<int,int>> q;
   for(int i=0;i<STATES;i++){
      d[i]=sizes[i]<=p?0:1000000000;
      if(!d[i])q.push({0,i});
   }
   while(!q.empty()){
     auto [neg,i]=q.top();q.pop();
     if(-neg!=d[i])continue;
     for(int j=0;j<210;j++){
       int k=advance[i*210+j];int t=fee[j]-neg;
       if(d[k]>t){d[k]=t;q.push({-t,k});}
     }
   }
   // Certify all inequalities, independently of traversal order.
   for(int i=0;i<STATES;i++){
     assert(d[i]>=0 && (sizes[i]>p || d[i]==0));
     for(int j=0;j<210;j++)assert(d[advance[i*210+j]]<=d[i]+fee[j]);
   }
 }
}

