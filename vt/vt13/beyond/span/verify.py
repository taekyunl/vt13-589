"""Standalone certificate and coverage checks. No floating point or optimization."""
from pathlib import Path as P
from itertools import combinations
from collections import Counter
from functools import lru_cache
import json,sys
if not __debug__:raise RuntimeError("Use Python 3.11 with assertions")
wt=int.bit_count
def rev(x,n):return int(format(x,'0%db'%n)[::-1],2)
def delete(x):
 s=format(x,'013b')
 return {int(s[:i]+s[i+1:],2)for i in range(13)}
D=[delete(x)for x in range(8192)]
Y=[[] for y in range(4096)]
for x,t in enumerate(D):
 for y in t:Y[y].append(x)
assert all(len(t)==14 for t in Y)
def hull(L,k):
 X=[x for x,w in L];A=[w for x,w in L]
 assert len(X)==len(set(X)) and all(type(v)==int and v>0 for v in A)
 assert type(k)==int and 0<k and all(type(x)==int and 0<=x<8192 for x in X)
 adj=[sum(1<<i for i,y in enumerate(X)if D[y]&D[x])for x in X]
 @lru_cache(None)
 def opt(s):
  if not s:return 0
  i=s.bit_length()-1
  return max(opt(s^(1<<i)),A[i]+opt(s&~adj[i]))
 assert opt((1<<len(X))-1)<=k
def dual(key,table,d,typ,h0,target):
 z=json.loads(P(key+'.json').read_text())
 p=z['p'];a=z['a'];B=sum(p)
 assert len(p)==4096 and all(type(v)==int and v>=0 for v in p) and type(a)==int and a>0
 q=[sum(p[y]for y in t)-a for t in D]
 for c,w in z['cl']:
  assert c and len(c)==len(set(c)) and type(w)==int and w>0 and 0<=min(c)<=max(c)<8192
  assert all(D[x]&D[y]for x,y in combinations(c,2))
  B+=w
  for x in c:q[x]+=w
 for f,w in z['fans']:
  assert f and len(f)==len(set(f)) and type(w)==int and w>0 and 0<=min(f)<=max(f)<4096
  B+=w*(len(f)//2)
  for x,t in Counter(x for y in f for x in Y[y]).items():q[x]+=w*(t//2)
 for L,k,w in z.get('hull',[]):
  assert type(w)==int and w>0
  hull(L,k)
  B+=w*k
  for x,t in L:q[x]+=w*t
 assert B==z['total'] and min(q)>=0
 for v,n in [(q,13),(p,12)]:
  assert all(c==v[rev(i,n)]==v[-1-i]for i,c in enumerate(v))
 if 'hull'in z:q[0]=q[-1]=0
 assert q[0]==0
 lo=[(tuple(sorted(f)),w)for f,w in z['fans'] if min(map(wt,f))<=4 and max(map(wt,f))<=7 and len(f)<=13]
 hi=[(tuple(sorted(4095-y for y in f)),w)for f,w in z['fans'] if max(map(wt,f))>=8 and min(map(wt,f))>=5 and len(f)<=13]
 assert Counter(hi)==Counter(lo)==Counter((tuple(sorted(rev(y,12) for y in f)),w)for f,w in lo)
 lines=P(key+'-fan.dat').read_text().splitlines()
 assert len(lo)==int(lines[0])==len(lines)-1<=320
 saved=[]
 for t in lines[1:]:
  w,n,*f=map(int,t.split());assert n==len(f)
  saved.append((tuple(sorted(f)),w))
 assert Counter(saved)==Counter(lo)
 p0=[v-(d if typ=='all'or min(wt(i),12-wt(i))<=3 else 0)for i,v in enumerate(p)]
 assert min(p0)>=0 and max(p0+q)+sum(w for f,w in lo)<1000000000
 budget=(B-589*a-h0*d)//2
 assert list(map(int,P(table+'.dat').read_text().split()))==[budget]+p0+q
 assert 0<=target*min(p0[y]for y in range(4096)if wt(y)<=3)<=budget<200000000
 print(key,'budget',budget,'target',target,'hulls',len(z.get('hull',[])),'events',len(lo),end=' ')
 if d:print('caps if exhausted',[(B-k*a-2*(budget+1))//d for k in (587,588,589)])
 else:print()
specs={
 'base':('../cut/o.090','../axis/o.090-589',0,'end',0,3),
 'sum24':('../cut/e.122','../cut/e.122-t20397426',12200000,'end',24,3),
 'holes36':('../cut/g0.072','../cut/g0.072-c52285730',7200000,'all',36,3),
 'sum23':('../narrow/k11.5','../narrow/k11.5-h23',11944864,'end',23,3),
 'eleven':('../narrow/k11','../narrow/k11',0,'end',0,11)}
def logcheck(file,n,head=False):
 totals=Counter()
 raw=P(file+'.log').read_text().splitlines();assert raw[1].startswith('target ')
 a=raw[1].split()
 key={549064:'base',23317:'sum24',193127:'holes36',33912:'sum23',62232:'eleven'}[n]
 assert key==file or (key=='eleven' and file.endswith("11"))
 row,table,d,typ,h0,target=specs[key]
 w=list(map(int,P(table+'.dat').read_text().split()))
 assert raw[0]=='Minimum low hole fee '+str(min(w[1+y]for y in range(4096)if wt(y)<=3))
 assert a[::2]==['target','margin','assignments','first','stop','step','cap','depth']
 assert int(a[1])==target and int(a[3])==w[0] and int(a[5])==n and int(a[11])==1
 assert int(a[13])==(200000 if key=='base' else 10**12)
 assert 0<=int(a[7])<int(a[9])<=n
 count=first=int(a[7]);last=int(a[9]);lim=int(a[13])
 assert int(a[15])==0
 for row in raw[2:]:
  if row.startswith('stats '):
   t=row.split();assert int(t[1])==count-first and int(t[3])==totals['done'] and int(t[9])==totals['nodes']
   assert t[::2]==['stats','done','over','root','nodes','deep','leaves','live','open','seconds']
   assert list(map(int,t[5:18:2]))==[totals['over'],totals['initial'],totals['nodes'],0,totals['leaves'],0,totals['open']]
   continue
  if row.startswith(('FULL ','PART ')):continue
  assert row.startswith('case '),row
  i,money,lb,nodes,deep,leaf,survive,ok=map(int,row.split()[1:])
  assert i==count and survive==deep==0 and ok in (0,1)
  assert 0<=nodes<=lim and (nodes==lim or ok==1)
  assert (money<0 or lb>money)==(nodes==0)
  totals.update({'done':ok,'open':1-ok,'over':int(money<0),'initial':int(money>=0 and lb>money),'nodes':nodes,'leaves':leaf})
  count+=1
 if head:assert raw[-1].startswith('stats ') and first==0 and count==60000 and last==62232
 else:
  assert count==last
  assert raw[-1].split()[1:]==[str(totals['done']),'of',str(count-first)]
  assert raw[-1].startswith('FULL')==(first==0 and last==n and not totals['open'])
 assert int(a[1])==(11 if n==62232 else 3)
 assert 794*(n+totals['leaves'])<2**31
 print(file,first,count,dict(totals))
 return first,count,totals
if __name__=='__main__':
 import hashlib
 files=P("span_job_hashes.txt").read_text().splitlines()
 assert len(files)==24
 for rec in files:
  sha,name=rec.split("  ",1)
  assert hashlib.sha256(P(name).read_bytes()).hexdigest()==sha
 print('Shannon source and search input file hashes',len(files))
 for spec in specs.values():dual(*spec)
 for file,n in [('base',549064),('holes36',193127),('sum24',23317),('sum23',33912)]:
  assert P(file+'.log').exists(),file
  a,b,t=logcheck(file,n)
  assert a==0 and b==n
  if file=='base':assert t['open']==429576 and t['done']==119488
  else:assert t['open']==0
 assert P('first11.log').exists()
 if P('first11.log').exists():
  split=0;agg=Counter()
  for name,start,end in [('first11',0,60000),('mid11',60000,61000),('next11',61000,61500),('last11',61500,62000),('top11',62000,62232)]:
   assert P(name+'.log').exists(),name
   a,b,t=logcheck(name,62232,name=='first11')
   assert (a,b)==(start,end) and t['open']==0
   split+=b-a
   agg.update(t)
  print('eleven branches verified',split,'of 62232, nodes',agg['nodes'])
  assert split==62232 and agg['open']==0
 from follow import verify
 verify()
