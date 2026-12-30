"""Turn the last traversal into a pure count of rows left uncovered.
No price events, look-ahead, exchange assumptions or boundary pruning."""
from pathlib import Path
import sys
r=Path(sys.argv[1]); f=(r/'woven.cpp').read_text()
def replace(u,v):
    global f
    assert f.count(u)==1,u
    f=f.replace(u,v)
def patch(u,v,t):
    global f
    i=f.index(u);j=f.index(v,i)
    f=f[:i]+t+f[j:]
replace('constexpr int stride = 131072;','constexpr int stride = 1;')
f=f.replace('10678568','1')
replace('assert(reserveFee==9000000&&nl[0]>=10000000&&margin==144462660);','assert(reserveFee==1&&nl[0]==1&&margin<=8);')
patch(' cin>>margin0;', ' for(int y=0;y<M;y++){', ''' cin>>margin0;assert(cin && margin0>0 && margin0<=8);
 fill_n(price,M,1);fill_n(cost,N,0);
''')
replace('target=atoi(argv[1]);setup();','target=0;setup();')
replace('Table rootTable=prepare();init_events(argv[2]);','Table rootTable=prepare();')
replace('look::init(argv[2]);','')
replace('precomputePure();joint::init();','precomputePure();')
replace('const Table& yes=joint::accept(e.code);','const Table& yes=compatible[e.code];')
patch('    if(holes)return true;', '#include "../../../recent589/unit.inc"', '''    assert(!holes);++now.leaf;
    #pragma omp critical
    {
      cout<<"core "<<part;
      for(int k=0;k<dep;k++){int x=look::chosen[k];cout<<" "<<(x>=N?N+columns[x-N]:x);}
      cout<<endl;
    }
    return true;
 }
''')
patch(' int first=0,last=0,step=1;', ' int total=0,done=0,', ''' int first=0,last=0,step=1;
 assert(freq==0 && cap>0);
 vector<int> task;
 if(string(argv[1])=="all"){
   for(int j=0;j<(int)pieces.size();j++)task.push_back(j);
 }else if(string(argv[1])=="sample"){
   int n=atoi(argv[2]);
   assert(n>0 && n<(int)pieces.size());
   for(int j=0;j<n;j++)task.push_back((long long)j*pieces.size()/n);
 }else{
   ifstream fs(argv[1]);assert(fs);int val;
   while(fs>>val){assert(val>=0&&val<(int)pieces.size());task.push_back(val);}
   assert(fs.eof());
 }
 last=task.size();assert(last>0);
 vector<long long> fuelPer(last,cap);
 cout<<"holes "<<margin<<" assignments "<<pieces.size()<<" jobs "<<last<<" cap "<<cap<<endl;
''')
patch('     // The template has to be applied', '     now.force=unitx;', '''     assert(p.money>=0&&p.h==0);
     now.all=visit(press::start,avail,press::root,pairm::base0,trit::root,t,t,p.money,0,init,d,E,A,pure,0);
''')
patch('     cout<<"case "', '   }\n   cout<<"stats "', '''     if(!val.all)cout<<"capped "<<task[a+r]<<" "<<val.nodes<<"\\n";
''')
replace('const int block=400;','const int block=2000;')
replace('open==0&&first','open==0&&first') if 'open==0&&first' in f else None
# Input and output costs are 0 and 1, respectively. The rounded table is empty.
Path('pure.cpp').write_text(f)
