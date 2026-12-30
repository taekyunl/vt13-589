"""Unpack the actual Lean lookup tables, cross-check C++ inputs and price every low cover independently."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import ast,json,re,sys
assert __debug__
R=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else Path(__file__).resolve().parents[3]
u=R/'uniform'
b=R/'vt13/beyond'
N,M=8192,4096
obj=json.loads((b/'cut/o.090.json').read_text())
margin,*data=map(int,(b/'axis/o.090-589.dat').read_text().split())
P=data[:M];Q=data[M:]
assert margin==144462660 and P==obj['p'] and len(Q)==N and min(P+Q)>=0
wt=int.bit_count
r=lambda x,n:int(f'{x:0{n}b}'[::-1],2)
source=(u/'SpanLowData.lean').read_text()
def decode(key):
    defs=dict(re.findall('^(?:private )?def ('+key+r'\d*) : VT.Light.Tree .*? := (.*)$',source,re.M))
    assert defs
    def parse(s):
        k=0;vals={}
        def aux():
            nonlocal k
            if s.startswith('(.leaf ',k):
                j=s.index(')',k+7)
                if s[k+7]=='(':j+=1
                v=ast.literal_eval(s[k+7:j]);k=j+1
                return [v]
            if s.startswith('(.branch ',k):
                k+=9;ev=aux();assert s[k]==' ';k+=1;od=aux();assert s[k]==')';k+=1
                assert len(ev)==len(od)
                return [x for t in zip(ev,od)for x in t]
            t=re.match(key+r'\d+',s[k:])[0];k+=len(t)
            return parse(defs[t])
        a=aux();assert k==len(s);return a
    return parse(defs[key])
parents=[set()for _ in range(M)];balls=[set()for _ in range(N)]
for y in range(M):
    bits=f'{y:012b}'
    for i in range(13):
        for d in '01':
            x=int(bits[:i]+d+bits[i:],2);parents[y].add(x);balls[x].add(y)
    assert len(parents[y])==14
assert decode('pt')==P
sets=obj['fans'];cliques=obj['cl']
assert decode('qt')==[(sum(1<<y for y in F),w) for F,w in sets]+[(0,0)]*(1024-len(sets))
assert decode('st')==[f for f,w in sets]+[[]]*(1024-len(sets))
assert decode('ct')==[(c,w) for c,w in cliques]+[([],0)]*(512-len(cliques))
A=obj['a'];assert A==10**8
q=[sum(P[y] for y in d)-A for d in balls]
tags=[0]*N;fan=[0]*N
B=sum(P)
for j,(c,w)in enumerate(cliques):
    assert w>0 and len(set(c))==len(c) and all(balls[x]&balls[z]for x,z in combinations(c,2))
    B+=w
    for x in c:
        q[x]+=w;tags[x]=tags[x]*1024+(j+1)
for j,(f,w)in enumerate(sets):
    assert w>0 and len(set(f))==len(f) and max(map(wt,f))-min(map(wt,f))<=1
    B+=w*(len(f)//2)
    for x,k in Counter(x for y in f for x in parents[y]).items():
        if k>=2:
            q[x]+=w*(k//2)
            fan[x]=fan[x]*1024+(j+1)
assert decode('ht')==fan and decode('rt')==tags and q==Q
assert B==59188925320 and (B-589*A)//2==margin
assert all(P[y]==P[M-1-y]==P[r(y,12)]for y in range(M))
assert all(Q[x]==Q[N-1-x]==Q[r(x,13)]for x in range(N))
t=(u/'SpanAttach.lean').read_text().split('namespace Low\n')[1].split('end Low')[0]
low,high=[int(k,16) for k in re.findall(r'def (?:left|right) := (0x[0-9a-f]+)',t)]
assert low==sum(1<<i for i,(f,_)in enumerate(sets)if min(map(wt,f))<=4)
assert high==sum(1<<i for i,(f,_)in enumerate(sets)if max(map(wt,f))>=8)
assert not low&high
def canon(F):return tuple(sorted(F))
L=Counter((canon(f),w) for j,(f,w)in enumerate(sets)if low>>j&1)
H=Counter((canon(M-1-y for y in f),w) for j,(f,w)in enumerate(sets)if high>>j&1)
assert L==H==Counter((canon(r(y,12)for y in f),w) for f,w in L.elements())
k,*rows=(b/'cut/o.090-fan.dat').read_text().splitlines()
lst=[list(map(int,line.split()))for line in rows]
assert int(k)==len(lst)==251 and all(m==len(f)for w,m,*f in lst)
assert L==Counter((canon(f),w) for w,m,*f in lst)
print('6 Lean trees, P 4096, Q 8192, cliques 200, sets 982, events 251 per end, reversal and complement PASS')
print('B',B,'threshold',margin,'nonnegative',min(q))
def verify(labels):
    used=set();hits=Counter()
    for x in labels:
        d=balls[x]if x<N else {x-N}
        assert (wt(x)<=4 if x<N else wt(x-N)<=3) and used.isdisjoint(d)
        used.update(d)
        for j,(w,_,*f) in enumerate(lst):hits[j]+=len(d.intersection(f))%2
    assert all(y in used for y in range(M)if wt(y)<=3)
    before=margin-sum(Q[x]if x<N else P[x-N]for x in labels)
    left=before-sum(lst[j][0]*(k//2)for j,k in hits.items())
    rem={y for y in range(M)if wt(y)==4 and y not in used}
    # Split each remaining input price equally between the rows it would cover.
    eligible={x for y in rem for x in parents[y]if not balls[x]&used}
    d={x:len(balls[x]&rem)for x in eligible}
    cost={y:min([P[y]]+[Q[x]//d[x]for x in parents[y]&eligible])for y in rem}
    assert all(sum(cost[y]for y in rem&balls[x])<=Q[x]for x in eligible)
    # A single new choice costs at least its price plus each currently
    # odd event it toggles. This is used one row at a time, never summed.
    if sum(cost.values())<=left:
        hot=[(set(f),w)for j,(w,_,*f)in enumerate(lst)if hits[j]%2]
        def inc(s):return sum(w for f,w in hot if len(f&s)%2)
        cheap={x:Q[x]+inc(balls[x]) for x in eligible}
        best=max(min([P[y]+inc({y})]+[cheap[x]for x in parents[y]&eligible]) for y in rem)
        if best>left:return left,best,before
        # Dual ascent. A new event already odd is worth at least half its
        # weight per new contact, even if more than one choice toggles it.
        val={x:2*Q[x]+inc(balls[x])for x in eligible}
        H={y:2*P[y]+inc({y})for y in rem}
        p0={y:min([H[y]]+[val[x]//d[x]for x in parents[y]&eligible])for y in rem}
        spare={x:val[x]-sum(p0[y] for y in rem&balls[x]) for x in eligible}
        for y in sorted(rem,key=lambda y:len(parents[y]&eligible)):
            part=parents[y]&eligible
            rise=min([H[y]-p0[y]]+[spare[x]for x in part])
            assert rise>=0
            p0[y]+=rise
            for x in part:spare[x]-=rise
        assert all(sum(p0[y]for y in rem&balls[x])<=val[x] for x in eligible)
        return left,(sum(p0.values())+1)//2,before
    return left,sum(cost.values()),before
for name in sys.argv[2:]:
    seen=set();records=[]
    for line in Path(name).read_text().splitlines():
        if not line.startswith('WIT '):continue
        i,left,v,*labels=map(int,line.split()[1:])
        assert tuple(sorted(labels))not in seen
        seen.add(tuple(sorted(labels)))
        l,t,before=verify(labels)
        assert l==left and t>l,(i,left,v,l,t)
        records.append((t-l,t-before))
    assert records
    print('ID',i,'distinct covers',len(records),'minimum gap',min(a for a,b in records))
