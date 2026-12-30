"""Optional single-source replay, no handoff minima or historical logs required.
Run from the archive root. A failed, interrupted or capped job proves nothing."""
import argparse,os,sys,tempfile,subprocess,hashlib
from pathlib import Path
if not __debug__:raise SystemExit('assertions required')
ap=argparse.ArgumentParser()
ap.add_argument('--first',type=int,default=0)
ap.add_argument('--stop',type=int,default=549064)
ap.add_argument('--ids',type=Path,help='one integer per line instead of first/stop')
ap.add_argument('--cap',type=int,default=100000000000)
ap.add_argument('--out',type=Path,required=True)
arg=ap.parse_args()
root=Path.cwd()
ops=root/'vt/atlas/joined589/round20/ops'
b=root/'vt/vt13/beyond'
tasks=list(range(arg.first,arg.stop)) if arg.ids is None else list(map(int,arg.ids.read_text().split()))
assert 0<arg.cap<=10**12 and len(set(tasks))==len(tasks)>0 and 0<=min(tasks)<=max(tasks)<549064
def edit(s,a,b):
    assert s.count(a)==1,a
    return s.replace(a,b)
with tempfile.TemporaryDirectory()as tmp:
    d=Path(tmp)
    # Earlier prefixes may have 3,4 or 9 selected words. Plans of size below 6
    # are omitted, i.e. some possible exchange prunes are not used.
    s=(ops/'../../../joint589/joint.inc').read_text()
    s=edit(s,'assert(na>=5&&na<=8);','assert(na>=3&&na<=9);')
    s=edit(s,'assert(slack>=0);','if(slack<0)continue;')
    (d/'exchange.inc').write_text(s)
    v=(ops/'woven.cpp').read_text()
    v=edit(v,'#include "../../../joint589/joint.inc"','#include "exchange.inc"')
    v=edit(v,'if(now.leaf<=1)','if(true)')
    v=edit(v,'int extra,rows,one,two,full;','int extra,rows,one,two; long long full;')
    v=edit(v,'assert(p.choice[0]!=N && p.choice[11]!=N);',
    '''if(p.choice[0]==N || p.choice[11]==N){
          now.extra=-1;result[r]=now;continue;
        }''')
    # For these rows Normal + protected labels 1 and 2048 fail at once.
    (d/'fresh.cpp').write_text(v)
    (d/'all.dat').write_text(str(len(tasks))+'\n'+''.join(f'{i} {arg.cap} 0\n'for i in tasks))
    with arg.out.open('xb')as stream:
        subprocess.run(['g++','-std=c++17','-O3','-march=native','-fopenmp','-DFAST=1','-DCUT2=1','-DBETA=0','-DSCOPE=2','-I.',d/'fresh.cpp','-o',d/'fresh'],cwd=ops,check=True)
        with (b/'axis/o.090-589.dat').open('rb')as ip:
            subprocess.run([d/'fresh','3',b/'cut/o.090-fan.dat','0','0',d/'all.dat'],cwd=ops,env=dict(os.environ,OMP_NUM_THREADS=os.getenv('OMP_NUM_THREADS','1'),OMP_DYNAMIC='FALSE'),stdin=ip,stdout=stream,check=True)
n=0;k=0;hits=0;leaves=0;nodes=0;blocked=0
with arg.out.open()as f:
    assert next(f).strip()=='Minimum low hole fee 9000000'
    assert next(f).strip()==f'target 3 margin 144462660 assignments 549064 first 0 stop {len(tasks)} step 1 cap 0 depth 0'
    for s in f:
        if s.startswith('WIT '):hits+=1
        elif s.startswith('case '):
            t=list(map(int,s.split()[1:]))
            assert len(t)==18 and t[0]==tasks[k] and not t[6] and t[14] in (0,1) and 0<=t[3]<=arg.cap and (t[14] or t[3]==arg.cap)
            k+=1;n+=t[14];nodes+=t[3];leaves+=t[5];blocked+=t[9]<0
        elif s.startswith('stats '):
            a=s.split()
            assert list(map(int,[a[j]for j in (1,3,9,13,15,17)]))==[k,n,nodes,leaves,0,k-n]
        elif s.startswith(('FULL ','PART ')):
            assert s.strip().split()[1:]==[str(n),'of',str(k)] and not next(f,None)
            break
        else:raise ValueError(s[:120])
    else:raise ValueError('missing footer')
assert k==len(tasks) and hits==leaves
print('replay',k,'closed',n,'protected',blocked,'capped',k-n,'nodes',nodes,'covers',hits,flush=True)
if k!=n:raise SystemExit(2)
