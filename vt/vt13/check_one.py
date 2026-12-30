from check_cores import *
from hashlib import sha256
import sys
def verify_one(name):
 records=Path(name).read_text().splitlines()
 raw=[list(map(int,s.split()[1:]))for s in records if s.startswith('core ')]
 assert records[-1].startswith('total ') and int(records[-1].split()[3])==len(raw)
 norm=bool(int(records[0].split()[-1]))
 found=set();hist=Counter();complete=set();seen=set();unset=[]
 for row in raw:
  c=tuple(sorted(x for x in row if x<N))
  h=[x-N for x in row if x>=N]
  assert len(h)<=1 and c not in found
  found.add(c)
  assert not norm or 0 in c
  if not h:
   complete.add(c);continue
  r=min(c,rev(c))
  key=sha256(str(r).encode()).hexdigest()[:16]
  src=Path('dual1')/(key+'.json')
  seen.add(key)
  if not src.exists():
   unset.append(key);continue
  w=json.loads(src.read_text())
  if r==min(tuple(x for x in cores[0] if x!=30),tuple(x for x in cores[0] if x!=3840)):
   w=json.loads(Path('edge30.json').read_text())
   if 30 in r:w=[w[int(f'{y:012b}'[::-1],2)]for y in range(4096)]
  if r!=c:w=[w[int(f'{y:012b}'[::-1],2)]for y in range(4096)]
  k=bound(c,w,h)
  hist[k]+=1
  if k>585:print('Unresolved',key,k,h)
 assert complete=={c for c in cores if not norm or 0 in c}
 print('cores',len(raw),'complete',len(complete),'1-miss representatives',len(seen),'missing certificates',len(unset))
 print('1-miss bounds', sorted(hist.items()))
 assert not unset and max(hist)<=585
 print('PASS',name)
if __name__=='__main__':verify_one(sys.argv[1])
