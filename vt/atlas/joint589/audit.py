"""Integer experiment ledger. This does not verify correctness of C++ pruning."""
from pathlib import Path as P
from collections import Counter
from hashlib import sha256
from rerun import read
assert __debug__
for file in ('ledger','tail','unit','rest','double','deep','ext'):
    for line in open(file+'.sha256'):
        h,p=line.split()
        assert sha256(P(p.replace('../../beyond/','../../vt13/beyond/')).read_bytes()).hexdigest()==h,p
with open('../cut589/pending.txt') as f:
    head=next(f)
    T={int(l.split()[0]):list(map(int,l.split())) for l in f}
assert len(T)==190686
lines=open('global/new.tsv').readlines()
assert len(lines)==len(T) and set(T)=={int(l.split()[0])for l in lines}
visits=0
for name,cap in [('full',1000000),('deep',70000000)]:
    assert open(name+'.log').readlines()[1].strip()==f'Rows {len(lines)} mode 0 cap {cap}'
    rows=read(name)
    assert len(rows)==len(lines)
    pending=[]
    for (i,r,w,h,d),line in zip(rows,lines):
        assert i==int(line.split()[0])and 0<=w<=cap and not h and d in (0,1) and (d or w==cap)
        if not d:pending.append(line)
    visits+=sum(t[2]for t in rows)
    print(name,'fixed pairs',len(lines),'closed',len(rows)-len(pending),'unresolved',len(pending))
    lines=pending
    if name=='full':assert P('deep.tsv').read_text()==''.join(lines)
assert not lines
print('Fixed pairs traversal nodes including retries',visits)
new=set();nodes=0
for name in ('joint','retry','tail','unit','rest','double'):
    steps=[list(map(int,l.split()))for l in open(name+'.dat')]
    n,=steps.pop(0)
    A={i for i,*_ in steps}
    assert n==len(steps)==len(A) and not A&new
    if name=='joint':assert A=={i for i,q in T.items() if q[3]==3 and q[1]<76000000}
    elif name=='tail':assert A=={i for i,q in T.items() if q[3]<=1 and q[1]<72250000}
    elif name=='unit':assert A=={i for i,q in T.items() if q[3]<=1 and 72250000<=q[1]<81700000}
    elif name=='double':assert A=={i for i,q in T.items() if q[3]==2 and q[1]<74000000}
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
    if name in ('retry','tail'):assert not todo
    print(name,'jobs',n,'closed',len(done),'nodes',vis,'one',singles,'pair events',pairs,'full cuts',last,'leaves',leaves,'live 0')
opened=set(T)-new
print('Traversal nodes including retries',nodes,'Newly resolved',len(new))
print('Remaining distribution',sorted(Counter((T[i][3],T[i][-1])for i in opened).items()))
print('New minimum balance',min(T[i][1]for i in opened))
print('Resolved in the representative search',549064-len(opened),'pending',len(opened))
with open('pending.txt','w')as f:
    f.write(head)
    for i in sorted(opened):print(*T[i],file=f)

