#if BATCH
 if(__builtin_popcount(open.options[j])==2 && __builtin_popcount(un[j/32]&(1U<<(j%32)))){
    Table t=open;
    int step=0;Events v=prev;
    for(int g=0;g<10;g++)for(unsigned u=un[g];u;u&=u-1){
       int r=32*g+__builtin_ctz(u);
       if(!t.options[r])continue;
       unsigned b=t.options[r]&32767;
       if(!b){++unitx;return true;}
       Edge e=edges[r][__builtin_ctz(b)];
       int disc=e.code>=N&&holes>0;
       Events next;
       left-=e.fee-disc*reserveFee+use(next,v,e.code);
       if(left<0){++unitx;return true;}
       holes-=disc;v=next;
       E-=usedEdges[e.code];A^=own[e.code];pure&=freePure[e.code];need-=need&&isPairHole[e.code];
       const Table& yes=joint::accept(e.code);
       for(int i=0;i<C;i++)t.options[i]&=yes.options[i];
       look::chosen[dep++]=e.code;
       ++step;
    }
    assert(step);
    transit+=step-1;
    return visit(t,left,holes,v,dep,E,A,pure,need);
 }
#endif
