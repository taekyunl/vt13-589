from protect import *
from grow import remaining
assert __debug__
def audit():
    T,F=check()
    A=set(T)-F
    zsum=0
    S0={i for i,r in T.items()if r[2]==4}
    assert S0.isdisjoint(F) and len(S0)==7518
    new=set()
    for name in ('four','first','second','lower','shelf','cap','lower2'):
        if name=='lower2' and not P('lower2.log').exists():continue
        steps=[list(map(int,l.split()))for l in open(name+'.dat')]
        n,=steps.pop(0)
        assert n==len(steps)==len({i for i,*_ in steps})
        f=open(name+'.log')
        assert next(f).strip()=='Minimum low hole fee 9000000'
        assert next(f).strip()==f'target 3 margin 144462660 assignments 549064 first 0 stop {n} step 1 cap 0 depth 0'
        ids=set();done=set();z=nodes=deep=cuts=0
        for l in f:
            if l.startswith('case '):
                i,m,v,w,u,a,b,c,g,d=map(int,l.split()[1:])
                j,cap,k=steps[z]
                assert i==j and i in A and m==T[i][0] and g==T[i][5]
                assert k==T[i][-1] and d in (0,1) and 0<w<=cap and (d or w==cap) and a==b==0
                assert 0<=u+c<=w
                z+=1;nodes+=w;deep+=u;cuts+=c;ids.add(i)
                if d:done.add(i)
                T[i][-2]=max(T[i][-2],cap)
            elif l.startswith('stats '):
                assert l.startswith(f'stats {z} done {len(done)} over 0 root 0 nodes {nodes} deep {deep} leaves 0 live 0 open {z-len(done)} seconds ')
            else:
                assert l.strip()==f'PART {len(done)} of {n}' and n==z and not next(f,None)
                break
        else:raise AssertionError('missing footer')
        assert (ids<=S0)==(name in ('four','first','second'))
        assert not ids&new
        new|=done;zsum+=nodes
        print(name,'jobs',n,'closed',len(done),'nodes',nodes,'cuts',cuts)
    assert not S0-new
    opened=A-new
    assert all(T[i][2]<=3 for i in opened)
    print('Traversal nodes',zsum,'Newly resolved',len(new),'from template',len(F))
    print('Remaining joint distribution',sorted(Counter((T[i][2],T[i][-1])for i in opened).items()))
    print('New minimum balance',min(T[i][0]for i in opened))
    print('Resolved in the representative search',549064-len(opened),'pending',len(opened))
    with open('pending.txt','w')as f:
        f.write(open('../triangle/pending.txt').readline())
        for i in sorted(opened):print(i,*T[i],file=f)
    # The quad counts are diagnostic only.
    tests=Counter()
    for x,y in zip(open('../quad/bound.log'),open('../quad/pair.log'),strict=True):
        i,b,*_=map(int,x.split())
        j,np,fee,nm,ex,ey,hy,hz,hg,wy,wz,wg,H,V,saved=map(int,y.split())
        assert i==j
        if i not in opened:continue
        tests['present']+=1;tests['exceeds']+=V>b;tests['forceOne']+=H>0
    assert tests['present']==sum(T[i][-1]==0 for i in opened)
    print('Individual z1 witnesses at pending IDs',sorted(tests.items()))
if __name__=='__main__':audit()

