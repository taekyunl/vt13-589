"""A simple dual split for all supplied terminal prefixes, checking the actual Lean masks and prices."""
from verify589 import *
from collections import defaultdict
here=Path(__file__).resolve().parent
def packed(k,z,s):
    m=re.findall(r'^private def '+k+str(z)+r' : ℕ := (0x[a-z0-9]+)$',s,re.M)
    assert len(m)==1
    return int(m[0],16)
def certify(k,path,goal):
    obj=json.loads((here/path).read_text())
    s=(here/f'Fixed{k}.lean').read_text()
    code=set(obj['prefix'])
    assert len(code)==k and code=={r(x,13)for x in code}
    for z in [0,1]:
        c={x^(z*(N-1))for x in code}
        plist=obj['price'][::-1]if z else obj['price']
        assert len(plist)==M and all(type(t)==int and 0<=t<2**32 for t in plist)
        block=set().union(*(balls[x]for x in c))
        assert len(block)==sum(len(balls[x])for x in c)
        valid=[x for x in range(N) if not balls[x]&block]
        a=min(sum(plist[y] for y in balls[x]) for x in valid)
        assert a==obj['A'] and k+sum(plist)//a==goal
        m=re.findall(r'^def prefix'+str(z)+r' .*? := \((0x[0-9a-f]+) : ℕ\).testBit',s,re.M)
        assert len(m)==1 and int(m[0],16)==sum(1<<x for x in c)
        assert packed('banned',z,s)==sum(1<<y for y in block)
        assert packed('table',z,s)==sum(t<<(32*y) for y,t in enumerate(plist))
    print('common inputs',k,'residual labels',len(valid),'min price',a,'total',sum(plist),'integer bound',goal)
    return code
ref=certify(54,'shared-4.json',586)
ref67=certify(67,'dual67-4.json',586)
ref72=certify(72,'dual4.json',581)
assert ref<=ref67<=ref72
def load_labels(file):
    for line in file.read_text().splitlines():
        if line.startswith('core '):yield list(map(int,line.split()[1:]))
        if line.startswith('WIT '):yield list(map(int,line.split()[4:]))
def costs(labels):
    used=set();hits=Counter();ws=set()
    assert len(labels)==len(set(labels))
    for x in labels:
        assert 0<=x<N+M
        if x<N:assert wt(x)<=4;ws.add(x)
        else:assert wt(x-N)<=3
        S=balls[x] if x<N else {x-N}
        assert used.isdisjoint(S)
        used.update(S)
        for j,(w,_,*f) in enumerate(lst):hits[j]+=len(S.intersection(f))%2
    assert all(y in used for y in range(M) if wt(y)<=3)
    rem={y for y in range(M) if wt(y)==4 and y not in used}
    active={x for y in rem for x in parents[y] if not balls[x]&used}
    assert all(wt(x)==5 for x in active)
    degree={x:len(balls[x]&rem) for x in active}
    p={y:min([P[y]]+[Q[x]//degree[x] for x in parents[y]&active]) for y in rem}
    assert all(sum(p[y] for y in rem&balls[x])<=Q[x] for x in active)
    assert all(p[y]<=P[y] for y in rem)
    initial=sum(Q[x] if x<N else P[x-N] for x in labels)
    cut=initial+sum(lst[j][0]*(v//2) for j,v in hits.items())
    return ws,cut,cut+sum(p.values())
low=b/'audit_two.log'
hist=defaultdict(Counter);saved=[];rejected=[];allcases=[]
for f in [low,here/'509608.log',here/'534269.log']:
    for lab in load_labels(f):
        ws,t,u=costs(lab)
        allcases.append((ws,t,u))
        if t>margin:hist[f.name]['base']+=1
        elif u>margin:hist[f.name]['split']+=1
        else:
            assert ref<=ws
            if f==low:assert ref67<=ws
            hist[f.name]['core']+=1;saved.append(ws)
        if not ref<=ws:rejected.append(u-margin)
assert hist[low.name]==dict(base=298,split=47,core=23)
assert hist['509608.log']==dict(split=28)
assert hist['534269.log']==dict(split=21,core=26)
assert len(allcases)==443 and len(saved)==49 and set.intersection(*saved)==ref and min(rejected)>0
for group,row in hist.items():print(group,dict(row))
print('fixed 54 required by all 49 remaining records. Minimum excess without them',min(rejected))
for size in [589,588,587]:
    m=(B-size*A)//2
    print('fixed sample only',size,m,Counter('cost' if u>m else 'core' if ref<=ws else 'open' for ws,t,u in allcases))
