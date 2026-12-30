"""Translate oriented solutions to literal words and compare with insertion."""
from pathlib import Path
import sys
from collections import Counter
if not __debug__:raise SystemExit('assertions required')
here=Path(__file__).resolve().parent
def rev(x):return int(f'{x:013b}'[::-1],2)
def pair(x):return tuple(sorted(rev(k) for k in x))
D=[{(x%(1<<i))|((x>>(1+i))<<i)for i in range(13)}for x in range(8192)]
rows={y for y in range(4096)if y.bit_count()<=3}
low={0,1,3,7,2048,3072,3584}
def parse(path,m,reference=False):
    out={};dups=0;protected=Counter();leaves=0;heads=0
    targets=[0,0,249077,391857]
    with path.open()as f:
        if not reference:
            assert next(f).strip()=='Minimum low hole fee 1'
            assert next(f).strip()==f'holes {m} assignments {targets[m]} jobs {targets[m]} cap 100000000000'
        last=None
        for s in f:
            if s.startswith('core '):
                fields=list(map(int,s.split()[1:]))
                if not reference:
                    idx=fields.pop(0);assert 0<=idx<targets[m]
                C=tuple(sorted(x for x in fields if x<8192))
                U=tuple(sorted(x-8192 for x in fields if x>=8192))
                assert 0 in C and not {5,11,23,5120,6656,7424}.intersection(C)
                assert all(x>=0 and x.bit_count() in (0,2,3,4)for x in C)
                G=set().union(*(D[x]for x in C))
                assert len(G)==sum(len(D[x])for x in C)
                assert len(U)<=m and rows-G==set(U) and len(set(U))==len(U)
                assert C not in out
                out[C]=U;leaves+=1
                if low<=G:protected[len(U)]+=1
            elif reference:continue
            elif s.startswith('stats '):
                a=s.split();k=int(a[1])
                assert k>heads and k==int(a[3]) and int(a[13])==leaves and int(a[17])==0 and int(a[15])==0
                heads=k
            else:
                assert s.strip()==f'FULL {heads} of {heads}' and heads==targets[m] and not next(f,None)
                break
        else:
            if not reference:raise ValueError('missing FULL footer')
    print('oriented',path.name,len(out),'by unfilled',sorted(Counter(map(len,out.values())).items()),'protected',sorted(protected.items()))
    return out
def check(m):
    ref=parse(here.parent/'small/audit_two.log',2,True)
    got=parse(here/f'all{m}.log',m)
    full=set(got)|{pair(c) for c in got}
    assert {c for c in full if len(rows-set().union(*(D[x]for x in c)))<=2}==ref.keys()
    cuts=Counter(len(rows-set().union(*(D[x]for x in c)))for c in full)
    print('exact matches with 368 prior covers after reversal')
    print('full',len(full),sorted(cuts.items()))
    print('canonical',len({min(c,pair(c))for c in full}))
if __name__=='__main__':check(int(sys.argv[1]))
