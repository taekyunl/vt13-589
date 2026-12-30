"""Integer experiment ledger. This does not verify correctness of C++ pruning."""
from pathlib import Path as P
from collections import Counter
from hashlib import sha256
assert __debug__
for file in ("sample","wave","retry","top","again"):
    for line in open(file+'.sha256'):
        h,p=line.split()
        assert sha256(P(p.replace('../../beyond/','../../vt13/beyond/')).read_bytes()).hexdigest()==h,p
with open('../joint589/pending.txt') as f:
    head=next(f)
    T={int(l.split()[0]):list(map(int,l.split())) for l in f}
assert len(T)==167736
new=set();nodes=0
for name in ('sample','wave','retry','top','again'):
    steps=[list(map(int,l.split()))for l in open(name+'.dat')]
    n,=steps.pop(0)
    A={i for i,*_ in steps}
    assert n==len(steps)==len(A) and not A&new
    if name=='sample':assert A=={q[0]for q in sorted(T.values(),key=lambda q:q[1]-q[7],reverse=True)[:240]}
    elif name=='wave':assert A=={i for i,q in T.items()if q[1]<78000000 and q[3]==2}
    elif name=='top':assert A=={i for i,q in T.items()if q[3]<2 and q[1]<82500000}
    else:assert A==todo
    f=open(name+'.log')
    assert next(f).strip()=='Minimum low hole fee 9000000'
    assert next(f).strip()==f'target 3 margin 144462660 assignments 549064 first 0 stop {n} step 1 cap 0 depth 0'
    done=set();z=vis=deep=cuts=leaves=pairs=singles=last=0
    for l in f:
        if l.startswith('case '):
            i,m,v,w,u,a,b,c,g,extra,plans,one,two,full,d=map(int,l.split()[1:])
            j,cap,k=steps[z]
            assert i==j and m==T[i][1] and g==T[i][6] and v==T[i][2],(i,j,m,v,T[i])
            assert k==T[i][-1] and d in (0,1) and 0<w<=cap and (d or w==cap) and b==0
            assert 0<=u+c<=w and min(extra,plans,a,one,two,full)>=0
            z+=1;vis+=w;deep+=u;cuts+=c;leaves+=a;singles+=one;pairs+=two;last+=full
            if d:done.add(i)
            else:T[i][-2]=max(T[i][-2],w)
        elif l.startswith('stats '):
            assert l.startswith(f'stats {z} done {len(done)} over 0 root 0 nodes {vis} deep {deep} leaves {leaves} live 0 open {z-len(done)} seconds '),l
        else:
            assert l.strip()==f'PART {len(done)} of {n}' and n==z and not next(f,None),l
            break
    else:raise AssertionError('missing footer')
    new|=done;nodes+=vis;todo=A-done
    if name=='retry':assert not todo
    print(name,'jobs',n,'closed',len(done),'nodes',vis,'one',singles,'pair events',pairs,'full cuts',last,'leaves',leaves,'live 0')
opened=set(T)-new
print('Traversal nodes including retries',nodes,'Newly resolved',len(new))
print('Remaining distribution',sorted(Counter((T[i][3],T[i][-1])for i in opened).items()))
print('New minimum balance',min(T[i][1]for i in opened))
print('Resolved in the representative search',549064-len(opened),'pending',len(opened))
with open('pending.txt','w')as f:
    f.write(head)
    for i in sorted(opened):print(*T[i],file=f)

