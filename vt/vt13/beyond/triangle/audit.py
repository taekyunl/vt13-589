from pathlib import Path as P
from collections import Counter
import sys
sys.path.insert(0,'../thrust')
from alpha import erase,labels,verify_geometry
from hard import signature
from functools import lru_cache
assert __debug__
def data():
    S={int(l.split()[0]):tuple(map(int,l.split()[1:]))for l in list(open('../thrust/pending.txt'))[1:] if l.split()[5]=='0'}
    assert len(S)==282160
    Z={int(l.split()[0]):tuple(map(int,l.split()[4:]))for l in open('../thrust/units.txt') if int(l.split()[0]) in S}
    assert list(S)==list(Z)
    return S,Z

def audit():
    path=verify_geometry()
    S,Z=data()
    B,*p=map(int,open('../axis/o.090-589.dat').read().split())
    assert len(p)==12288 and B==144462660
    P0=p[:4096];Q=p[4096:]
    fees=[];events=[]
    for l in list(open('../cut/o.090-fan.dat'))[1:]:
        w,n,*Y=map(int,l.split());assert len(set(Y))==n
        fees.append(w);events.append(set(Y))
    assert len(fees)==251
    signed={x:erase(x) for x in range(8192) if x.bit_count()<=3}
    signed.update({8192+(1<<i):{1<<i}for i in range(12)})
    nonloop={x:signature(x) for x in signed if x<8192 and x.bit_count()==2}
    active={x:[i for i,e in enumerate(events) if len(y&e)%2]for x,y in signed.items()}
    Y2={y for y in range(4096)if y.bit_count()==2}
    Y1={1<<j for j in range(12)}
    masks={x:sum(1<<y for y in d) for x,d in signed.items()}
    pairsMask=sum(1<<y for y in Y2);unitMask=sum(1<<y for y in Y1)
    def pay(X):
        f=sum(P0[x-8192] if x>=8192 else Q[x] for x in X)
        hits=Counter(i for x in X for i in active[x])
        return f+sum(fees[i]*(k//2) for i,k in hits.items())
    forced=[];negative=[];f=open('z1.log');assert next(f).strip()=='Minimum low hole fee 9000000'
    total=0;guard=0;yes=0;even=0;group=Counter()
    for i,(m,v,j,h,t,g,b,limit) in S.items():
        q,left,old,u,cap=map(int,job.readline().split())
        assert (q,left,old,u,cap)==(i,m,v,j,150000)
        idx,state,n,k,money,*X=map(int,next(f).split())
        assert idx==i and state in (-1,1) and 0<=k<=n<=cap
        total+=n;guard+=k
        W=Z[i]
        assert j==sum(x>=8192 for x in W)
        assert all(x in nonloop or x>=8192 for x in W)
        assert all(x.bit_count()==3 and x not in (11,6656) and x<8192 for x in X)
        family=(0,*W,*X)
        assert len(set(family))==len(family)
        cover=0
        for x in family:
            assert not cover & masks[x]
            cover |= masks[x]
        assert cover&unitMask==unitMask
        reserve=9000000*max(0,3-j)
        assert m==B-pay((0,*W))-reserve
        e,R,d=55,2047,0
        for x in W:
            if x>=8192:continue
            k1,r,u1=nonloop[x]
            assert R&r==r
            e-=k1;R^=r;d^=u1
        L=R&~d; c=min(e,R.bit_count()); c-=(c-e)%3
        hit=L.bit_count()-path[L] > c-d.bit_count()//2
        if hit:even+=1
        group[j,state]+=1
        if state==1:
            assert not hit and X and cover&pairsMask==pairsMask and money==B-pay(family)-reserve>=0
            yes+=1
        else:
            assert not X and money==0
            forced.append(i)
            negative.append(' '.join(map(str,(i,*(x for x in W if x<8192))))+'\n')
    assert not next(f,None) and not next(job,None)
    print('IDs, balances, budget and erasures checked',len(S),'positive witnesses',yes,'reported negative',len(forced))
    print('Initial DFS visits',total,'prunes',guard)
    print('Even-site cuts',even)
    print('Unit holes and verdicts',sorted(group.items()))
    assert yes==275878 and len(forced)==6282
    pairs=''.join(negative)
    if '--build' in sys.argv:P('negative.txt').write_text(pairs)
    else:assert P('negative.txt').read_text()==pairs
    V=[x for x in range(8192) if sum(i+1 for i in range(13)if x>>i&1)%14==0]
    U=set()
    for x in V:
        Y=erase(x);assert U.isdisjoint(Y);U.update(Y)
    assert len(U)==4096 and len(V)==586 and Z[534269]==tuple(x for x in V if x.bit_count()==2)
    print('ID 534269 admits VT0(13) with 586 inputs covering all 4096 received words')
if __name__=='__main__':
    with open('first.dat') as job:audit()
