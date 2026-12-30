// Bits with odd incidence so far, for each of the active rounded inequalities.
constexpr int NB=5;
struct Events {uint64_t v[NB];};
Events incs[N+K];
int weight[NB*64];
void init_events(const char *file){
  ifstream in(file);
  int size; in>>size;assert(in&&size>0&&size<=NB*64);
  for(int z=0;z<size;z++){
    int w,c;in>>w>>c;assert(in&&w>0&&c>0&&c<=13);
    weight[z]=w;
    for(int k=0;k<c;k++){
      int y;in>>y;assert(in&&0<=y&&y<M);
      for(int x:parents[y])incs[x].v[z/64]^=1ULL<<(z%64);
      for(int j=0;j<K;j++)if(y==columns[j])incs[N+j].v[z/64]^=1ULL<<(z%64);
    }
  }
}
inline int use(Events& next,const Events& cur,int code){
 const auto& inc=incs[code];int total=0;
 for(int k=0;k<NB;k++){
   auto hit=cur.v[k]&inc.v[k];
   next.v[k]=cur.v[k]^inc.v[k];
   while(hit){total+=weight[64*k+__builtin_ctzll(hit)];hit&=hit-1;}
 }
 return total;
}
