"""Length 13 integer upper bounds with low outputs covered. No solver needed."""
from pathlib import Path
from collections import Counter
import json
if not __debug__:raise RuntimeError('Assertions required')
N=8192
def ball(x):
 b=f'{x:013b}'
 return {int(b[:i]+b[i+1:],2) for i in range(13)}
D=[ball(x)for x in range(N)]
required={y for y in range(4096) if bin(y).count('1')<=3}
def rev(c):return tuple(sorted(int(f'{x:013b}'[::-1],2) for x in c))
def bound(core,w,missing=()):
 assert len(w)==4096 and all(type(t)==int and t>=0 for t in w)
 assert all(0<=x<N and bin(x).count('1')<=4 for x in core)
 used=set().union(*(D[x] for x in core))
 assert len(used)==sum(len(D[x])for x in core)
 assert required-used==set(missing)
 blocked=used.union(missing)
 a=min(sum(w[y]for y in d)for d in D if d.isdisjoint(blocked))
 assert a>0
 return len(core)+sum(w)//a
cores=[tuple(map(int,s.split(' words ')[1].split()))for s in open('perfect13.log')if s.startswith('core ')]
def verify():
 assert len(set(cores))==len(cores)==64 and set(map(rev,cores))==set(cores)
 hist=Counter()
 for c in cores:
  j=cores.index(min(c,rev(c)))
  w=json.loads(Path(f'dual/{j}.json').read_text())
  if cores[j]!=c:w=[w[int(f'{y:012b}'[::-1],2)]for y in range(4096)]
  k=bound(c,w)
  hist[k]+=1
  assert k<=586
  if k==586:
   a=sum((i+1)*((c[0]>>i)&1)for i in range(13))%14
   assert a in (0,7)
   assert c==tuple(x for x in range(N)if bin(x).count('1')<=4 and sum((i+1)*((x>>i)&1)for i in range(13))%14==a)
   print('upper 586, core',cores.index(c)+1,'VT',a)
 print('PASS 64 conditional integer bounds',sorted(hist.items()))
if __name__=='__main__':verify()
