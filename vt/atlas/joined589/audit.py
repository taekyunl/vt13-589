"""Ledger check only. The traversal itself is replayed with replay.py."""
from collections import Counter
import hashlib,sys
from pathlib import Path as P
assert __debug__
for s in open('inputs.sha256'):
 h,f=s.split()
 assert hashlib.sha256(P(f.replace('../../beyond/','../../vt13/beyond/')).read_bytes()).hexdigest()==h
f=open('../frontier589/pending.txt')
header=next(f)
T={int(s.split()[0]):list(map(int,s.split())) for s in f}
assert len(T)==135478
T0={int(s.split()[0]):list(map(int,s.split())) for s in P('../couple589/pending.txt').read_text().splitlines()[1:]}
def tasks(tag):
 lines=P(tag+'.dat').read_text().splitlines()
 Z=[list(map(int,s.split())) for s in lines[1:]]
 assert int(lines[0])==len(Z)==len({i for i,_,_ in Z})
 return Z
def read(tag,name,quiet=False):
 Z=tasks(tag)
 l=open(name+'.log')
 assert next(l).strip()=='Minimum low hole fee 9000000'
 assert next(l).strip()==f'target 3 margin 144462660 assignments 549064 first 0 stop {len(Z)} step 1 cap 0 depth 0'
 counts=Counter()
 A={};done=set();cuts=0;t=0
 for s in l:
    if s.startswith('case '):
        i,m,v,w,u,a,b,c,g,extra,plans,one,two,full,d,*ab=map(int,s.split()[1:])
        j,cap,k=Z[len(A)]
        assert i==j and m==T0[i][1] and g==T0[i][6] and v==T0[i][2],(i,j,m,v,T[i])
        assert k==T0[i][-1] and d in (0,1) and 0<w<=cap and (d or w==cap) and b==0
        assert 0<=u+c<=w and min(extra,plans,a,one,two,full)>=0 and len(ab)in (0,3)
        if ab:
            assert min(ab)>=0 and ab[1]<=w
            cuts+=ab[1]
        A[i]=(w,cap,d)
        if d:done.add(i)
        counts.update(nodes=w,deep=u,open=1-d,done=d,leaves=a,live=b,cuts=c)
    elif s.startswith('WIT '):
        assert len(s.split())>4
    elif s.startswith('stats '):
        assert s.startswith('stats %d done %d over 0 root 0 nodes %d deep %d leaves %d live 0 open %d seconds '%(len(A),counts['done'],counts['nodes'],counts['deep'],counts['leaves'],counts['open']))
        t=float(s.split()[-1])
    else:
        assert s.strip()=='PART'+f' {len(done)} of {len(Z)}' and len(A)==len(Z)
        assert not next(l,None) and t>0
        break
 else: raise ValueError('No end marker in '+name)
 if not quiet:
    print(name,'total',len(Z),'closed',len(done),'open',len(Z)-len(done),'nodes',counts['nodes'],'filter',cuts,'leaves',counts['leaves'],'seconds',t)
 return A,done
def pair(name,l,r):
 a,d=l;b,e=r
 assert a.keys()==b.keys()
 shared=d&e
 u=sum(a[j][0]for j in shared);v=sum(b[j][0]for j in shared)
 print(name,'shared completions',len(shared),'visits',u,v,'saved %',round(100*(1-v/u),3)if u else None,'new',len(e-d),'regressed',len(d-e))
def main():
 orig={i:r[-2] for i,r in T.items()}
 for t in ['hold','random']:
    b=read(t,'../frontier589/'+t+'4')
    a=read(t,t+'-bound')
    c=read(t,t+'-combined')
    e=read(t,t+'-pair')
    pair(t+' cash',b,a);pair(t+' table',a,c);pair(t+' parity',c,e);pair(t+' overall',b,e)
    assert b[1]<=a[1]<=c[1]<=e[1] and not (e[1]&T.keys())
 done=set();tried=set();units=Counter();cost=0
 Z={};R={}
 for t in 'wave early late long last all push more titan'.split():
    if '--partial' in sys.argv and not P(t+'.log').exists():continue
    a,d=read(t,t);Z[t]=a;R[t]=set(a)-d
    assert a.keys()<=T.keys() and not done&a.keys()
    cost+=sum(w for w,c,f in a.values())
    tried.update(a)
    done.update(d)
    for i,(w,c,f) in a.items():
        if not f:T[i][-2]=max(T[i][-2],w)
        else:units[T[i][3]]+=1
 for t in ['early','late']:
    assert all(Z[t][i][1]==Z['wave'][i][0]for i in Z[t])
 assert set(Z['early']).isdisjoint(Z['late']) and Z['early'].keys()|Z['late'].keys()==R['wave']
 assert Z['long'].keys()==R['early'] and Z['last'].keys()==R['late']
 assert Z['wave'].keys().isdisjoint(Z['all']) and Z['wave'].keys()|Z['all'].keys()==T.keys()==tried
 y,d=read('ctrl','ctrl')
 assert d==R['wave']==y.keys()
 for subset in [d, d-R['early']-R['late']]:
    nodes=sum(Z[t][i][0]for t in ('early','late','long','last')for i in subset&Z[t].keys()if Z[t][i][2])
    baseline=sum(y[i][0]for i in subset)
    print('same branch control',len(subset),'visits',baseline,nodes,'saved %',round(100*(1-nodes/baseline),3))
 if '--partial' not in sys.argv:
    u,hard=read('seven','seven')
    assert hard==u.keys()==Z['titan'].keys()-R['titan']
    pair('expensive', (u,hard),({i:Z['titan'][i] for i in u},hard))
    x,done2=read('cross','cross')
    assert x.keys()==Z['all'].keys()-R['all']|R['push'] and done2==x.keys()
    assert Z['push'].keys()<=R['all'] and Z['more'].keys()==R['push']
    assert Z['titan'].keys()<=R['all']-Z['push'].keys()
    assert all(Z['titan'][i][1]==orig[i] for i in Z['titan'])
 print('visits including retries',cost,'unit',sorted(units.items()))
 print('new',len(done),'cumulative',549064-len(T)+len(done),'pending',len(T)-len(done))
 if '--partial' in sys.argv:return
 with open('pending.txt','w')as out:
    out.write(header)
    for i in sorted(T.keys()-done):print(*T[i],file=out)
 P('closed.txt').write_text(''.join(str(i)+'\n'for i in sorted(done)))
if __name__=='__main__':main()
