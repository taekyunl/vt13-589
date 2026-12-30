"""Ledger check only. The traversal itself is replayed with replay.py."""
from collections import Counter
import hashlib,sys
from pathlib import Path as P
assert __debug__
for s in open('inputs.sha256'):
 h,f=s.split()
 assert hashlib.sha256(P(f.replace('../../beyond/','../../vt13/beyond/')).read_bytes()).hexdigest()==h
f=open('../recent589/pending.txt')
header=next(f)
T={int(s.split()[0]):list(map(int,s.split())) for s in f}
assert len(T)==144790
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
    print(name,'total',len(Z),'closed',len(done),'open',len(Z)-len(done),'nodes',counts['nodes'],'joint cuts',cuts,'leaves',counts['leaves'],'seconds',t)
 return A,done
def pair(name,l,r):
 a,d=l;b,e=r
 assert a.keys()==b.keys()
 shared=d&e
 u=sum(a[j][0]for j in shared);v=sum(b[j][0]for j in shared)
 print(name,'shared completions',len(shared),'visits',u,v,'saved %',round(100*(1-v/u),3)if u else None,'new',len(e-d),'regressed',len(d-e))
def main():
 hot={i for i,_,_ in tasks('../recent589/extreme')}
 assert len(hot)==240
 for t in ['hold','random']:
    b=read(t,'../recent589/'+t+'-n')
    a=read(t,t+'3');d=read(t,t+'4')
    pair(t+' ternary',b,a);pair(t+' prices',a,d);pair(t+' combined',b,d)
    assert b[1]<=a[1]<=d[1]
    assert not ((d[1]-b[1])&T.keys())
 done=set();covered=set();unresolved={};units=Counter()
 costs=0
 for t,old in [('front',''),('back','front'),('tough',''),('tense','tough'),('pick',''),('pivot','pick'),('press','pivot'),('rise',''),('repeat','rise'),('deep7',''),('other',''),('march',''),('finish','march')]:
    if '--partial' in sys.argv and not P(t+'.log').exists():continue
    a,d=read(t,t)
    assert a.keys()<=T.keys() and not done&a.keys()
    if old:
        assert a.keys()==unresolved[old]
        if t in ['tense','pivot','repeat']:
            assert {i:c for i,c,k in tasks(old)if i in a}=={i:c for i,c,k in tasks(t)}
    else:
        assert not covered&a.keys()
        covered|=a.keys()
    unresolved[t]=a.keys()-d
    done|=d
    costs+=sum(w for w,c,f in a.values())
    for i,(w,c,f) in a.items():
        if not f:T[i][-2]=max(T[i][-2],w)
        else:units[T[i][3]]+=1
 if P('control.log').exists():
    a,d=read('control','control')
    assert a.keys()<=done and a.keys()==(set(i for t in ['pivot','tense']for i,_,_ in tasks(t)if i not in unresolved[t]))
    print('agreed on',len(d),'of',len(a),'formerly capped branches')
 if P("recheck.log").exists():
    a,d=read("recheck","recheck")
    assert a.keys()=={i for i,_,_ in tasks('repeat') if i not in unresolved["repeat"]}
    print('agreed on',len(d),'of',len(a),'formerly capped branches')
 for name,other in [('aim','../recent589/hold-n'),('aim3','hold3'),('priced','hold4')]:
    ref=read("hold",other,True)
    times=[]
    for num in [1,2]:
        t='time-'+name+'-'+str(num)
        assert read("hold",t,True)==ref
        times.append(float(P(t+'.log').read_text().splitlines()[-2].split()[-1]))
    print(name,'hold times',times,'average',round(sum(times)/2,5))
 print('primary visits',costs,'new by unit',sorted(units.items()))
 print('hot tried',len(hot&covered),'closed',len(hot&done),'left',len(hot-done))
 print('new',len(done),'cumulative',549064-len(T)+len(done),'pending',len(T)-len(done))
 if '--partial' in sys.argv:return
 with open('pending.txt','w')as out:
    out.write(header)
    for i in sorted(T.keys()-done):print(*T[i],file=out)
 P('closed.txt').write_text(''.join(str(i)+'\n' for i in sorted(done)))
if __name__=='__main__':main()
