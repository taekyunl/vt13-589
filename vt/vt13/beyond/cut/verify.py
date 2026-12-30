"""Check integer certificates and the range accounting of archived searches.
Use the C++ commands to independently reproduce exhaustive traversal.
"""
from pathlib import Path
import subprocess,sys,hashlib,re,json
from checkprice import fee
if not __debug__:raise RuntimeError('Assertions are required')

def record(file,m,target,count,begin,end,nodes=None):
    a=Path(file+'.log').read_text().splitlines()
    assert a[1].startswith(f'target {target} margin {m} assignments {count} first {begin} stop ')
    assert int(a[1].split()[9])>=end
    k=begin;t=0;r=-1
    for l in a[2:]:
        if not l.startswith('range '):continue
        w=l.split()
        i,j=int(w[1]),int(w[2])
        assert i==k and i<j<=end
        assert r<=int(w[4])<=int(w[5])
        r=int(w[5])
        t+=int(w[7])
        assert int(w[9])==t
        k=j
    assert k==end
    if end==count:
        assert a[-1].startswith(('PART 'if begin else 'FULL ')+str(end-begin)+' nodes '+str(t)+' elapsed ')
    if nodes is not None:assert t==nodes
    print('Log',file,'range',begin,end,'nodes',t)
    return t
m,p,f=fee('f092',591)
record('fan3',m,3,89994,0,89994,1054308969)
m,p,f=fee('o.090',591)
record('o3',m,3,35110,0,35110,219434696)
record('o0',m,0,111378,0,111378,2125228628)
fee('t0',591)
m,p,f=fee('o.090',590)
from collections import Counter
def event(stem,p,f):
    z=json.loads(Path(stem+'.json').read_text())
    rows=z['fans']
    def wt(x):return bin(x).count('1')
    assert all(max(map(wt,q))-min(map(wt,q))<=1 for q,t in rows)
    low=Counter((tuple(sorted(q)),w)for q,w in rows if min(map(wt,q))<=4)
    high=Counter((tuple(sorted(4095-y for y in q)),w)for q,w in rows if max(map(wt,q))>=8)
    rev=Counter((tuple(sorted(int(f'{y:012b}'[::-1],2) for y in q)),w)for q,w in low.elements())
    assert low==high==rev
    raw=Path(stem+'-fan.dat').read_text().splitlines()
    assert len(raw)-1==int(raw[0])==sum(low.values())<=320
    events=[list(map(int,l.split()))for l in raw[1:]]
    assert all(k==len(q)for w,k,*q in events)
    assert low==Counter((tuple(q),w)for w,k,*q in events)
    assert max(p+f)+sum(w for w,k,*q in events)<2**31
    assert sum(w*(k//2) for w,k,*q in events)<2**31
    print('Parity events',stem,len(events),'reflection, complement, size and arithmetic checked')
event('o.090',p,f)
s=record('c590',m,3,378991,0,280000,88073720334)
u=record('p590',m,3,378991,280000,378991)
print('Two contiguous ranges',s+u)
caps=[]
for name,cap,n,v in [('g0.072',48700000,165217,14193583912),('g0.072',43000000,118620,3478349243),('g0.063',50000000,178107,10297071675)]:
    _,p,f=fee(name,590)
    event(name,p,f)
    d=min(p)
    file=name+'-c'+str(cap)
    assert list(map(int,Path(file+'.dat').read_text().split()))==[cap]+[x-d for x in p]+f
    record(file,cap,3,n,0,n,v)
    z=json.loads(Path(name+'.json').read_text())
    caps.append([(z['total']-z['a']*x-2*(cap+1))//d for x in range(587,591)])
assert list(map(min,zip(*caps)))==[64,50,36,22]
print('PASS normalized H caps',list(map(min,zip(*caps))))
for k,t,n,v in [(589,13,3299,3019381),(588,17,4452,8652315),(587,21,5230,24904029)]:
    m,p,f=fee('e.122',k)
    event('e.122',p,f)
    record(f'eh{k}-{t}',m,t,n,0,n,v)
    print('For',k,'min(L,R) at most',t-1)
a=Path('exact.log').read_text().splitlines()
assert a[1]=='9603 jobs' and a[-1].startswith('10040482626 step 1 est 10040482626 max 98048614 elapsed ')
print('PASS t0 separate C++ traversal log')
n=record('prefix',94462660,3,378991,0,280000,14699684837)
assert Path('prefix.log').read_text().splitlines()[-1].startswith(f'PART 280000 nodes {n} elapsed ')
assert u+n==371777855173
print('Rechecked using only parity search',u+n)
m,p,f=fee('e.122',589)
record('eh589-12',m,12,23317,0,23317,20112337719)
print('For 589 min(L,R) at most 11')
def checktails(cap,logname,n,v,result):
    m,p,f=fee('e.122',590)
    def endpoint(y):return bin(y).count('1') not in range(4,9)
    d=min(x for y,x in enumerate(p) if endpoint(y))
    assert d==12200000
    data=list(map(int,Path('e.122-t'+str(cap)+'.dat').read_text().split()))
    assert data==[cap]+[x-d*endpoint(y) for y,x in enumerate(p)]+f
    record(logname,cap,3,n,0,n,v)
    z=json.loads(Path('e.122.json').read_text())
    actual=[(z['total']-2*(cap+1)-z['a']*k)//d for k in [587,588,589]]
    assert actual==result
    print('PASS normalized L+R caps',actual)
checktails(13000000,'et13',7003,301588375,[41,33,25])
checktails(16700000,'et167',15312,8519931026,[40,32,24])
