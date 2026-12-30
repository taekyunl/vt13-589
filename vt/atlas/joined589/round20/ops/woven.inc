namespace press {
using V=__m256i;
V par[N+K],num[N+K],root;
inline V advance(V v,int x){return _mm256_xor_si256(_mm256_sub_epi16(v,num[x]),par[x]);}
V caps[N+K],initial;
V cross[N+K],start;
inline V liftSlot(V old,V pm,V qm,trit::S ts){
    V t=_mm256_maskz_set1_epi16(ts.a,1);
    t=_mm256_mask_set1_epi16(t,ts.b,2);
    V c=_mm256_srli_epi16(pm,10);
    V b=_mm256_subs_epu16(_mm256_add_epi16(_mm256_srli_epi16(_mm256_popcnt_epi16(qm),1),t),c);
    V d=_mm256_maskz_set1_epi16(_mm256_cmpgt_epi16_mask(b,_mm256_setzero_si256()),2);
    d=_mm256_mask_set1_epi16(d,_mm256_cmpgt_epi16_mask(b,_mm256_set1_epi16(3)),4);
    d=_mm256_mask_set1_epi16(d,_mm256_cmpgt_epi16_mask(b,_mm256_set1_epi16(6)),6);
    return _mm256_max_epu16(old,d);
}
inline int lower(V qm,V v,V avail,int E,int R,int need,trit::S ts){
 if(E>=12)return 0;
 auto p=_mm256_and_si256(v,_mm256_set1_epi16(1023));
 auto d=_mm256_subs_epu16(_mm256_popcnt_epi16(p),_mm256_srli_epi16(v,10));
 if(E<=SLOT_LIMIT)d=liftSlot(d,v,qm,ts);
 if(_mm256_testz_si256(d,d))return 0;
 auto h=_mm256_sad_epu8(d,_mm256_setzero_si256());
 int tot=_mm256_extract_epi64(h,0)+_mm256_extract_epi64(h,1)+_mm256_extract_epi64(h,2);
 // One mixed X3 consumes a loop and an edge, a triangle consumes 3 edges.
 int el=E-max(0,need-R);
 int m=min(2*el,(4*E+2*(R-need))/3);
 int q=max(0,(tot-4*el+5)/6);
 while(_mm256_cmpgt_epi16_mask(d,_mm256_set1_epi16(m+2*q)))++q;
 V t=_mm256_maskz_set1_epi16(ts.a,1);
 t=_mm256_mask_set1_epi16(t,ts.b,2);
 auto y=_mm256_subs_epu16(d,t);
 int k=0;
 for(int j=0;j<=9;j+=3)k+=pc(_mm256_cmpgt_epi16_mask(y,_mm256_set1_epi16(j)));
 int phi=trit::gap(ts)+3*k;
 int u=min(9*el,6*E+3*(R-need));
 q=max(q,(phi-u+5)/6);
 // A triangle uses two incident edges per vertex. A mixed label
 // uses one loop and one edge at its repeated vertex.
 if(E){
    V even=_mm256_and_si256(avail,_mm256_set1_epi16(-2));
    V next=_mm256_permutexvar_epi16(_mm256_setr_epi16(1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,0),even);
    V def=_mm256_subs_epu16(d,_mm256_add_epi16(even,next));
    if(!_mm256_testz_si256(def,def)){
       auto a=_mm256_sad_epu8(def,_mm256_setzero_si256());
       int res=_mm256_extract_epi64(a,0)+_mm256_extract_epi64(a,1)+_mm256_extract_epi64(a,2);
       q=max(q,(res+5)/6);
       while(_mm256_cmpgt_epi16_mask(def,_mm256_set1_epi16(2*q)))++q;
    }
 }
 return q;
}
void init(){
 alignas(32) unsigned short m[16]{},n[16]{};
 for(int j=13;j<79;++j){
    int y=columns[j];unsigned bits=oddPart[y]|lpPart[y];
    auto a=caps[N+j]=_mm256_maskz_set1_epi16(bits,1);
    initial=_mm256_add_epi16(initial,a);
    for(int x:parents[y])caps[x]=_mm256_add_epi16(caps[x],a);
 }
 assert(_mm256_cmpeq_epi16_mask(initial,_mm256_set1_epi16(11))==2047);
 for(int j=79;j<K;++j){
    int y=columns[j],t[3],l=0;
    for(int i=0;i<12;++i)if(y>>i&1){t[l]=i-l;++l;}
    assert(l==3);
    fill_n(m,16,0);fill_n(n,16,0);
    for(int a=0;a<3;++a)for(int b=0;b<a;++b){
       m[t[a]]|=1u<<t[b];m[t[b]]|=1u<<t[a];
    }
    if(t[0]==t[1]||t[1]==t[2])n[t[0]==t[1]?t[2]:t[0]]=1024;
    V u=par[N+j]=_mm256_load_si256((V*)m),w=num[N+j]=_mm256_load_si256((V*)n);
    if(t[0]==t[1]||t[1]==t[2])m[t[0]==t[1]?t[2]:t[0]]^=1u<<t[1];
    V q=cross[N+j]=_mm256_load_si256((V*)m);
    start=_mm256_xor_si256(start,q);
    for(int x:parents[y])cross[x]=_mm256_xor_si256(cross[x],q);
    root=_mm256_xor_si256(_mm256_add_epi16(root,w),u);
    for(int x:parents[y]){
       par[x]=_mm256_xor_si256(par[x],u);
       num[x]=_mm256_add_epi16(num[x],w);
    }
 }
 _mm256_store_si256((V*)m,root);
 for(int i=0;i<16;++i)assert(m[i]==(i<10?10240:0));
 for(int x=0;x<N+K;++x){
   int e=usedEdges[x]+(x>=N&&wt(columns[x-N])==3);
   _mm256_store_si256((V*)m,par[x]);_mm256_store_si256((V*)n,num[x]);
   alignas(32) unsigned short v[16]{};
   _mm256_store_si256((V*)v,caps[x]);
   alignas(32) unsigned short q[16]{};
   _mm256_store_si256((V*)q,cross[x]);
   auto a=_mm256_subs_epu16(_mm256_popcnt_epi16(par[x]),_mm256_srli_epi16(num[x],10));
   alignas(32) unsigned short vals[16]{};
   _mm256_store_si256((V*)vals,liftSlot(a,num[x],cross[x],trit::delta[x]));
   int total=0,phi=trit::gap(trit::delta[x]);
   for(int i=0;i<10;++i){
     int d=__builtin_popcount((unsigned)m[i])-(n[i]>>10);
     int t=((trit::delta[x].a>>i)&1)+2*((trit::delta[x].b>>i)&1);
     assert(pc(q[i])%2==0);
     d=max({0,d,2*((pc(q[i])/2+t-(n[i]>>10)+2)/3)});
     assert(vals[i]==d);
     if(x<N && wt(x)==3)assert(d<=2*(v[i]/2+v[i+1]/2));
     if(x<N && wt(x)==3 && e==3)assert(d<=4);
     assert(!(d%2)&&d<=2*e);total+=max(d,0);
     int tr=((trit::delta[x].a>>i)&1)+2*((trit::delta[x].b>>i)&1);
     phi+=3*((max(0,d-tr)+2)/3);
   }
   assert(total<=6*e);
   if(x<N&&wt(x)==3){
     assert(total<=4*e&&phi<=(e==1?9:6*e));
     if(e==3) assert(_mm256_cmpgt_epi16_mask(_mm256_subs_epu16(_mm256_popcnt_epi16(par[x]),_mm256_srli_epi16(num[x],10)),_mm256_set1_epi16(4))==0);
     assert(e==0||e==1||e==3);
     if(e==1)assert(pc(own[x]>>11)==1);
   }else assert(phi<=6*e);
 }
}
}
