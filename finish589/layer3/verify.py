"""Verify the residual LP certificates with only integers, using insertion.
A reported PASS is conditional on the exhaustiveness of the list of cores."""
from pathlib import Path
from collections import Counter
import json,hashlib,sys
if not __debug__:raise SystemExit('assertions required')
folder=Path(__file__).resolve().parent
N,M=8192,4096
wt=int.bit_count
Y={y for y in range(M)if wt(y)<=3}
balls=[set()for _ in range(N)]
parents=[]
for y in range(M):
    s=f'{y:012b}'
    p={int(s[:j]+b+s[j:],2) for j in range(13)for b in '01'}
    assert len(p)==14
    for x in p:balls[x].add(y)
    parents.append(sum(1<<x for x in p))
def turn(x,k=13):return int(f'{x:0{k}b}'[::-1],2)
def rev(C):return tuple(sorted(map(turn,C)))
def load(rows):
    codes=set();hist=Counter()
    for s in rows:
        if not s.startswith('core '):continue
        _,*v=map(int,s.split()[1:])
        C=tuple(sorted(x for x in v if x<N))
        U=[x-N for x in v if x>=N]
        assert C not in codes and 0 in C and not {5,11,23,5120,6656,7424}.intersection(C)
        assert all(x>=0 and wt(x) in (0,2,3,4) for x in C)
        B=set().union(*(balls[x] for x in C))
        assert len(B)==sum(len(balls[x]) for x in C)
        assert len(U)==len(set(U))<=3 and set(U)==Y-B
        hist[len(U)]+=1;codes.add(C)
    return codes|{rev(c)for c in codes}
def prices(path):
    d=json.loads(path.read_text());p=d['price'];a=d['A']
    assert type(a)==int and a>0 and len(p)==M and all(type(x)==int and x>=0 for x in p)
    # A remaining word must be above weight 4 and cannot use any occupied row.
    bad=sum(1<<x for x in range(N) if wt(x)>=5 and sum(p[y]for y in balls[x])<a)
    return bad,a,sum(p),p
def verify(root,log,complete=True):
    lines=log.read_text().splitlines()
    if complete:
        assert lines[1]=='holes 3 assignments 391857 jobs 391857 cap 100000000000'
        assert lines[-1]=='FULL 391857 of 391857'
        assert all(not s.startswith('capped')for s in lines)
    codes=load(lines);assert codes
    print('codes',len(codes),'up to reversal',len({min(c,rev(c))for c in codes}),flush=True)
    library={path.name:prices(path)for path in sorted(root.glob('p*-*.json'))}
    assert library
    hist=Counter();ref=Counter();examples=[]
    checks=[];missing=[]
    for C in sorted(codes):
        best=10000;info=None
        for flip,Q in enumerate((C,rev(C))):
            B=set().union(*(balls[x]for x in Q))
            forbid=0
            for y in B:
                if wt(y)==4:forbid|=parents[y]
            for name,(bad,a,total,p)in library.items():
                if bad&~forbid:continue
                value=len(Q)*a+total-sum(p[y]for y in B)
                k=value//a
                if k<best:best=k;info=(name,flip,value,a)
            if best<=586:break
        if best>586:missing.append(C);continue
        name,flip,value,a=info
        h=len(Y-set().union(*(balls[x]for x in C)))
        hist[h,best]+=1;ref[name]+=1
        checks.append((hashlib.sha256(str(C).encode()).hexdigest(),h,best,name,flip,value,a))
    print('coverage',len(checks),'missing',len(missing),'out of',len(codes),'tables',len(ref),flush=True)
    print('by unused rows and certified cap',sorted(hist.items()),flush=True)
    if complete:
        if missing:print('first missing',missing[0],flush=True)
        assert len(checks)==len(codes) and not missing
        assert {i:sum(v for (j,k),v in hist.items() if j==i)for i in range(3)}=={0:8,1:48,2:312}
        body='word_set_sha256\tholes\tupper\ttable\treverse\tnumerator\tunit\n'+''.join('\t'.join(map(str,line))+'\n'for line in checks)
        saved=folder/'map.tsv'
        if saved.exists():assert saved.read_text()==body
        else:saved.write_text(body)
        print('PASS all listed cores have upper bound 586 or less.')
if __name__=='__main__':
    verify(folder/'certificates',folder/'all3.log') if len(sys.argv)==1 else verify(folder/'certificates',Path(sys.argv[1]),False)
