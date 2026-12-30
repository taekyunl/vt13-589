"""Audit job bookkeeping and input identity. Does not certify C++ pruning."""
from general.strict import read,two
from pathlib import Path
import hashlib
from collections import Counter
assert __debug__
for file in ['ledger.sha256','hashes']:
    for l in open(file):
        h,p=l.split()
        assert hashlib.sha256(Path(p.replace('../../beyond/','../../vt13/beyond/')).read_bytes()).hexdigest()==h,p
F=open('../../vt13/beyond/forge/pending.txt')
head=next(F)
T={int(l.split()[0]):list(map(int,l.split()))for l in F}
assert len(T)==215290
U=read()
assert set(T)==set(U)
new=set();nodes=0
for name in ('wave','retry','hall','again'):
    steps=[list(map(int,l.split()))for l in open(name+'.dat')]
    n,=steps.pop(0)
    A={i for i,*_ in steps}
    assert n==len(steps)==len(A) and not A&new
    if name=='wave':assert A=={i for i,q in T.items() if q[1]<70000000}
    elif name=='hall':assert A=={i for i,q in T.items() if 70000000<=q[1]<72250000 and q[3]>=2}
    else:assert A==todo
    f=open(name+'.log')
    assert next(f).strip()=='Minimum low hole fee 9000000'
    assert next(f).strip()==f'target 3 margin 144462660 assignments 549064 first 0 stop {n} step 1 cap 0 depth 0'
    done=set();z=vis=deep=cuts=0
    for l in f:
        if l.startswith('case '):
            i,m,v,w,u,a,b,c,g,*r,d=map(int,l.split()[1:])
            j,cap,k=steps[z]
            assert i==j and m==T[i][1] and g==T[i][6] and v==T[i][2]
            assert k==T[i][-1] and d in (0,1) and 0<w<=cap and (d or w==cap) and a==b==0
            assert 0<=u+c<=w
            if name in ('hall','again'):
                X,C=U[i]
                E=set().union(*(two[x]for x in C if len(two[x])==2))
                assert r==[len(E-{3,3072})],(i,r,E)
            else:assert not r
            z+=1;vis+=w;deep+=u;cuts+=c
            if d:done.add(i)
        elif l.startswith('stats '):
            assert l.startswith(f'stats {z} done {len(done)} over 0 root 0 nodes {vis} deep {deep} leaves 0 live 0 open {z-len(done)} seconds ')
        else:
            assert l.strip()==f'PART {len(done)} of {n}' and n==z and not next(f,None)
            break
    else:raise AssertionError('missing footer')
    new|=done;nodes+=vis;todo=A-done
    if name in ('retry','again'):assert not todo
    print(name,'jobs',n,'closed',len(done),'nodes',vis,'cuts',cuts)
opened=set(T)-new
print('Traversal nodes including retries',nodes,'Newly resolved',len(new))
print('Remaining joint distribution',sorted(Counter((T[i][3],T[i][-1])for i in opened).items()))
print('New minimum balance',min(T[i][1]for i in opened))
print('Resolved in the representative search',549064-len(opened),'pending',len(opened))
with open('pending.txt','w')as f:
    f.write(head)
    for i in sorted(opened):print(*T[i],file=f)

