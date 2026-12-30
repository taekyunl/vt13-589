"""From vt13 run python3 beyond/check_two.py. Rerun two.cpp for completeness."""
import sys,json,hashlib
sys.path.insert(0,'.')
from check_cores import required,bound,rev,Path,Counter,D
assert __debug__
base=Path('beyond')
def records(f):
    lines=Path(f).read_text().splitlines()
    assert lines[-1].startswith('total ')
    out={}
    for r in lines:
        if not r.startswith('core '):continue
        q=list(map(int,r.split()[1:]))
        c=tuple(sorted(x for x in q if x<8192))
        h=tuple(sorted(x-8192 for x in q if x>=8192))
        assert c not in out and len(set(q))==len(q) and len(c)>0
        assert all(0<=x<8192 and bin(x).count('1')<=4 for x in c)
        union=set().union(*(D[x]for x in c))
        assert sum(len(D[x])for x in c)==len(union)
        assert required-union==set(h)
        out[c]=h
    assert len(out)==int(lines[-1].split()[3])
    return out
bad={5,11,23}
bad.update(rev(bad))
def allowed(c):return c[0]==0 and bad.isdisjoint(c)
orig=records('one-all.log')
now=records(base/'two.log')
assert all(allowed(c) and len(h)<=2 for c,h in now.items())
assert {min(c,rev(c))for c,h in now.items() if len(h)<2}=={min(c,rev(c))for c in orig if allowed(c)}
hist=Counter()
reps=set()
print('normalized output rows by holes',sorted(Counter(map(len,now.values())).items()))
for c,h in now.items():
    if len(h)<2:continue
    r=min(c,rev(c))
    key=hashlib.sha256(str(r).encode()).hexdigest()[:16]
    reps.add(key)
    path=base/'dual2'/(key+'.json')
    w=json.loads(path.read_text())
    if r!=c:w=[w[int(f'{y:012b}'[::-1],2)] for y in range(4096)]
    a=bound(c,w,h)
    hist[a]+=1
    if a>585:print('upper',a,'representative',key,'holes',h)
assert reps=={t.stem for t in (base/'dual2').glob('*.json')}
print('two-hole certificates',len(reps),'upper bounds',sorted(hist.items()))
assert max(hist)<=586
print('PASS normalized cores with at most two low holes, using prior checks for zero and one')
audit=records(base/'audit_two.log')
assert all(allowed(c) and len(h)<=2 for c,h in audit.items())
assert {c for c,h in audit.items() if len(h)<2}=={c for c in orig if allowed(c)}
both={c for c in now}|{rev(c) for c in now}
assert set(audit)==both
print('Both orientations confirmed by insertion',len(audit),sorted(Counter(map(len,audit.values())).items()))
assert max(hist)==585
def valid(s):
    u=set().union(*(D[x] for x in s))
    assert len(u)==sum(len(D[x]) for x in s)
    assert allowed(s) and 8191 in s and all(8191-x not in bad for x in s)
    return len(s),len(required-u),4096-len(u)
v0={x for x in range(8192) if sum((k+1)*((x>>k)&1)for k in range(13))%14==0}
Z=v0-{1535,8180,8127}|{1023,8184,8191}
for removed,goal in [(set(),(586,0,6)),({30},(585,1,9)),({51},(585,2,10))]:
    h=valid(tuple(sorted(Z-removed)))
    print('witness',sorted(removed),'size, low holes, all holes',h)
    assert h==goal
