#ifndef UP
#define UP 0
#endif
#ifndef DOWN
#define DOWN 0
#endif
#ifndef LIMIT
#define LIMIT 2
#endif
#ifndef RATIO
#define RATIO 2
#endif
#ifndef BETA
#define BETA 1
#endif
#ifndef KICK
#define KICK 1
#endif
thread_local long long stoprain,transit,unitx;
inline int choose_path(const Table& s,const Table& restrictor,const Table& bound,const Table& cheap,Table& kept,int spare,unsigned* un,const Table& liquid,const Table& halfC,bool tight){
  __m512i scores[10],low=_mm512_set1_epi16(-1);
  const auto flag=_mm512_set1_epi16(ACTIVE);
  unsigned hard[10],heavy=0;
  for(int j=0;j<10;++j){
    auto m=_mm512_ternarylogic_epi32(_mm512_load_si512(s.options+32*j),_mm512_load_si512(bound.options+32*j),_mm512_load_si512(restrictor.options+32*j),0x80);
    if(tight)m=_mm512_ternarylogic_epi32(m,_mm512_load_si512(liquid.options+32*j),_mm512_set1_epi16(0x4000),0xe0);
#if DEAD
    if(_mm512_cmpeq_epi16_mask(m,flag))return -2;
#endif
    _mm512_store_si512(kept.options+32*j,m);
    auto q=_mm512_and_si512(m,_mm512_load_si512(cheap.options+32*j));
#if CUT2
    if(tight)q=_mm512_ternarylogic_epi32(m,_mm512_load_si512(halfC.options+32*j),_mm512_set1_epi16(0x4000),0xe0);
#endif
    auto count=_mm512_popcnt_epi16(m);
    auto t=_mm512_popcnt_epi16(q);
    un[j]=_mm512_cmpeq_epi16_mask(count,_mm512_set1_epi16(2));
    auto score=_mm512_sub_epi16(_mm512_add_epi16(count,_mm512_mullo_epi16(t,_mm512_set1_epi16(BETA))),_mm512_set1_epi16(1+BETA));
#if SCOPE
    // Primary key for non-unit rows: weighted cheap choices.
    auto score2=_mm512_add_epi16(_mm512_mullo_epi16(score,_mm512_set1_epi16(2)),
                _mm512_mullo_epi16(_mm512_sub_epi16(t,_mm512_set1_epi16(1)),_mm512_set1_epi16(SCOPE)));
    score=_mm512_mask_mov_epi16(score,_mm512_cmpge_epu16_mask(count,_mm512_set1_epi16(3)),score2);
#endif
#if FAST
    if(j>=2)score=_mm512_mask_add_epi16(score,(j==2?0xffff8000u:0xffffffffu)&_mm512_cmpge_epu16_mask(count,_mm512_set1_epi16(3)),score,_mm512_set1_epi16(160));
#elif UP || DOWN
    if(j>=2){
      auto mask=j==2?0xffff8000u:0xffffffffu;
      mask &= _mm512_cmpge_epu16_mask(count,_mm512_set1_epi16(LIMIT+1));
      score=_mm512_mask_add_epi16(score,mask,score,_mm512_set1_epi16(UP));
    }
    if(j<=2){
      auto mask=j==2?0x7fffu:0xffffffffu;
      mask &= _mm512_cmpge_epu16_mask(count,_mm512_set1_epi16(LIMIT+1));
      score=_mm512_mask_add_epi16(score,mask,score,_mm512_set1_epi16(DOWN));
    }
#endif
#if KICK
    hard[j]=_mm512_cmpeq_epi16_mask(q,flag);heavy|=hard[j];
#endif
#if HOLE
    auto nontrivial=_mm512_cmpge_epu16_mask(count,_mm512_set1_epi16(3));
    auto cap=_mm512_test_epi16_mask(m,_mm512_set1_epi16(0x4000));
    score=_mm512_mask_sub_epi16(score,cap&nontrivial,score,_mm512_set1_epi16(1));
#endif
    scores[j]=score;low=_mm512_min_epu16(low,score);
  }
  auto half=_mm256_min_epu16(_mm512_extracti32x8_epi32(low,1),_mm512_castsi512_si256(low));
  auto part=_mm_min_epu16(_mm256_castsi256_si128(half),_mm256_extracti128_si256(half,1));
  const unsigned best=_mm_extract_epi16(_mm_minpos_epu16(part),0);
  if(!best)return -2;
  if(best>=64000)return -1;
#if KICK
  if(heavy){
    int h=0;while(!hard[h])h++;
    int r=32*h+__builtin_ctz(hard[h]);
    unsigned keep=kept.options[r]&32767, cnt=0;
    for(int g=h;g<10;g++)cnt+=__builtin_popcount(hard[g]);
    if(cnt>7u*(RATIO-1)){++stoprain;return -2;}
#if RATIO==2
    if(cnt>1){
      for(unsigned b=keep;b;b&=b-1){
        int x=edges[r][__builtin_ctz(b)].code;
        if(x>=N){keep&=~(b&-b);continue;}
        for(int g=h;g<10;g++)if(hard[g]){
           auto m=_mm512_load_si512(compatible[x].options+32*g);
           if(_mm512_test_epi16_mask(m,m)&hard[g]){keep&=~(b&-b);break;}
        }
      }
      if(!keep){++stoprain;return -2;}
      kept.options[r]=ACTIVE|keep;
      return r;
    }
#endif
#if KICK==2
    return r;
#endif
  }
#endif
#if TIE==0
  for(int j=0;j<10;j++) {
    auto match=_mm512_cmpeq_epi16_mask(scores[j],_mm512_set1_epi16(best));
    if(match)return 32*j+__builtin_ctz(match);
  }
#else
  for(int j=9;j>=0;j--) {
    auto match=_mm512_cmpeq_epi16_mask(scores[j],_mm512_set1_epi16(best));
    if(match)return 32*j+31-__builtin_clz(match);
  }
#endif
  abort();
}
