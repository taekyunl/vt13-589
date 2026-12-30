"""Ledger check only. The traversal itself is replayed with replay.py."""
from collections import Counter
import hashlib,sys
from pathlib import Path as P
assert __debug__
for s in open('inputs.sha256'):
 h,f=s.split()
 assert hashlib.sha256(P(f.replace('../../beyond/','../../vt13/beyond/')).read_bytes()).hexdigest()==h
f=open('../couple589/pending.txt')
header=next(f)
T={int(s.split()[0]):list(map(int,s.split())) for s in f}
assert len(T)==159119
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
        assert i==j and m==T[i][1] and g==T[i][6] and v==T[i][2],(i,j,m,v,T[i])
        assert k==T[i][-1] and d in (0,1) and 0<w<=cap and (d or w==cap) and b==0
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
    print(name,'total',len(Z),'closed',len(done),'open',len(Z)-len(done),'nodes',counts['nodes'],'joint cuts',cuts,'leaves',counts['leaves'],'seconds',t)
 return A,done
def pair(name,l,r):
 a,d=l;b,e=r
 assert a.keys()==b.keys()
 shared=d&e
 u=sum(a[j][0]for j in shared);v=sum(b[j][0]for j in shared)
 print(name,'shared completions',len(shared),'visits',u,v,'saved %',round(100*(1-v/u),3)if u else None,'new',len(e-d),'regressed',len(d-e))
def main():
 prod=[]
 b=read('pilot','base')
 a=read('pilot','f')
 pair('pilot',b,a)
 prod.append(a)
 for tag in ('hold','random'):
    if '--early' in sys.argv and tag=='random':break
    b=read(tag,tag+'-record-branch')
    r=read(tag,tag+'-rank')
    a=read(tag,tag+'-'+('f' if tag=='hold'else 'n'))
    if tag=='hold':assert a==read(tag,'hold-n')
    pair(tag,b,a);pair(tag+'-isolate',r,a)
    prod.append(a)
    assert b[1]|r[1] <= a[1]
    for i in b[1]|r[1]:
        if i not in a[1]:print('closed by alternate',i)
 if '--early' in sys.argv:return
 a=read('extreme','extreme')
 b=read('../couple589/sample','../couple589/sample')
 pair('extreme',b,a)
 prod.append(a)
 sweep=read('sweep','sweep');prod.append(sweep)
 early=read('first','first');mid=read('mid','mid');near=read('near','near');late=read('last','last');bulk=read('bulk','bulk')
 assert len(set.union(*(set(a.keys())for a,d in prod)))==sum(len(a)for a,d in prod)
 tests={*sweep[0]}-sweep[1]
 for a,d in prod[:2]:tests.update(a.keys()-d)
 assert len(early[0])+len(mid[0])+len(near[0])+len(late[0])==len(tests)
 assert set(early[0])|set(mid[0])|set(near[0])|set(late[0])==tests
 assert set(bulk[0])==set(prod[2][0])-prod[2][1]
 assert set(early[0])==set(list(sweep[0])[:6500])-sweep[1]|(set(prod[0][0])-prod[0][1])|(set(prod[1][0])-prod[1][1])
 assert set(mid[0])==set(list(sweep[0])[6500:10000])-sweep[1]
 assert set(near[0])==set(list(sweep[0])[10000:12000])-sweep[1]
 assert set(late[0])==set(list(sweep[0])[12000:])-sweep[1]
 deep=read('deeper','deeper')
 assert set(deep[0])==set(bulk[0])-bulk[1]
 prod.extend((early,mid,near,late,bulk,deep))
 if P('final.dat').exists():
    final=read('final','final')
    assert set(final[0])==(set(early[0])-early[1])|(set(mid[0])-mid[1])|(set(near[0])-near[1])|(set(late[0])-late[1])
    prod.append(final)
 done=set()
 for a,d in prod:
    assert not d&done
    done|=d
    for i,(w,c,ok) in a.items():
        if not ok:T[i][-2]=max(T[i][-2],w)
 print('unresolved from sweep',len(set(sweep[0])-done),'random',len(set(prod[2][0])-done),'pilot and hold',len((set(prod[0][0])|set(prod[1][0]))-done))
 print('primary visits with retries',sum(sum(w for w,c,ok in a.values()) for a,d in prod))
 print('primary closed by unit',sorted(Counter(T[i][3] for i in done).items()))
 print('new',len(done),'cumulative',549064-len(T)+len(done),'pending',len(T)-len(done))
 with open('pending.txt','w')as out:
    out.write(header)
    for i in sorted(T.keys()-done):print(*T[i],file=out)
if __name__=='__main__':main()
