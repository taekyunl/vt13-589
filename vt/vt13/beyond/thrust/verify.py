"""Audit inputs, account for each bounded run, and regenerate the resume file.
Run alpha.py separately to check the uncompressed assignment list.
The recursive searches themselves are rerun by following README.md.
"""
from collections import Counter
from pathlib import Path as P
from functools import lru_cache
import sys,hashlib
from hard import records
from itertools import accumulate
assert __debug__
def sha():
    lines=P("checked.sha256").read_text().splitlines()
    for line in lines:
        h,s=line.split('  ')
        assert hashlib.sha256(P(s).read_bytes()).hexdigest()==h,s
    print('Shannon hash matches',len(lines))

p=list(map(int,P('../axis/o.090-589.dat').read_text().split()))[1:4097]
def loops(y):
    s=format(y,'012b')
    return '11' in s
def cheapest(lp):
    return list(accumulate(sorted(p[y] for y in range(4096) if y.bit_count()==2 and loops(y)==lp),initial=0))
nl=cheapest(False)
lp=cheapest(True)
assert len(nl)==56 and len(lp)==12
@lru_cache(None)
def lower(arg,quota):
    e,r,d,d0,a=arg
    best=10**9
    for t in range(e//3+1):
        for c in range(min(r,e-3*t)+1):
            h=e-3*t-c
            if 2*(c+h)<d+2*max(0,c-(d-d0)):continue
            for s in range(min(a,r-c)+1):
                ell=r-c-s
                if h<=17:best=min(best,nl[h]+lp[ell]-9000000*min(h+ell,quota))
    return best

def inputs():
    r={}
    with open('lift.log') as f:
        assert next(f).strip()=='Minimum low hole fee 9000000'
        n=spent=orig=after=over=0
        for i,m,v,j,h,t,arg in records():
            x,left,old,alt,best,raised,p4,p3=map(int,next(f).split())
            assert (i,m,v)==(x,left,old) and i not in r
            assert 0<=alt and best==max(old,alt) and min(raised,p4,p3)>=0
            r[i]=[m,v,j,h,t,lower(arg,max(0,3-j)),best,0]
            n+=best>old;spent+=raised;orig+=old;after+=best;over+=best>m
        assert next(f,None) is None
    assert len(r)==364445 and (n,spent,orig,after,over)==(269397,85779345,380714711132,396274833992,0)
    print('All start states',len(r),'improved',n,'transfers',spent,'ruled out by relay alone',over)
    print('At least one nonloop hole forced',sum(q[3]>=1 for q in r.values()))
    print('Unit holes plus necessary pair holes >=5',sum(q[2]+q[4]>=5 for q in r.values()))
    return r

def planned(name,r,opened):
    if name=='round1':
        return [(i,4000000 if q[2]==4 else (1100000 if q[0]<71000000 else 320000)) for i,q in r.items()]
    if name=='demo':return [(i,10000000) for i in list(r)[::1171]]
    if name=='hard':return [(i,120000000 if q[2]+q[4]>=6 else 24000000) for i,q in r.items() if q[2]+q[4]>=6 or q[3]>=3]
    if name=='deep':
        return [(i,120000000 if q[2]+q[4]>=5 else 48000000) for i,q in r.items() if i not in opened['hard'][1] and (q[2]+q[4]>=5 or q[3]>=3)]
    if name=='pairs':
        out=set().union(*(z[1]for z in opened.values()))
        return [(i,1600000000)for i,q in r.items() if i not in out and q[4]>=3]
    if name in ('fifty','two'):
        out=set().union(*(z[1]for z in opened.values()))
        if name=='two':return [(i,48000000)for i,q in r.items() if i not in out and q[4]>=2]
        return [(i,40000000)for i,q in r.items() if i not in out and (q[0]<=50000000 or (q[2]==2 and q[4]==2))]
    if name=='final50':return [(i,1750000000)for i in opened['fifty'][0]]
    if name=='twoB':return [(i,550000000)for i in opened['two'][0]]
    if name=='twoC':return [(i,2100000000)for i in opened['twoB'][0]]
    if name=='mixed':
        out=set().union(*(z[1]for z in opened.values()))
        return [(i,24000000) for i,q in r.items() if i not in out and q[2]==3 and q[4]==1]
    if name=='mixedB':return [(i,230000000)for i in opened['mixed'][0]]
    if name=='mixedC':return [(i,2050000000)for i in opened['mixedB'][0]]
    prev,cap={'three':('deep',256000000),'last':('three',1500000000)}[name]
    return [(i,cap) for i in opened[prev][0]]

def one(name,r,closed,opened):
    todo=planned(name,r,opened)
    assert len(set(i for i,k in todo))==len(todo)
    assert P(name+'.dat').read_text()==str(len(todo))+'\n'+''.join(f'{i} {k}\n'for i,k in todo)
    op=[];done=set();visits=cuts=0
    with open(name+'.log')as f:
        assert next(f).strip()=='Minimum low hole fee 9000000'
        assert next(f).strip()==f'target 3 margin 144462660 assignments 549064 first 0 stop {len(todo)} step 1 cap 0 depth 0'
        for n,(i,k) in enumerate(todo,1):
            row=next(f).split()
            assert row[0]=='case',row[:4]
            a,m,v,nodes,extra,leaf,live,c,res,ok=map(int,row[1:])
            assert a==i and [m,v]==r[i][:2] and res==r[i][5]
            assert 0<=c<=nodes<=k and ok in (0,1) and extra==leaf==live==0
            visits+=nodes;cuts+=c
            if ok:done.add(i)
            else:
                assert nodes==k and i not in closed
                op.append(i)
                r[i][-1]=max(r[i][-1],k)
            if n%2000==0 or n==len(todo):
                assert next(f).startswith(f'stats {n} done {len(done)} over 0 root 0 nodes {visits} deep 0 leaves 0 live 0 open {len(op)} seconds ')
        assert next(f).strip()==f'PART {len(done)} of {len(todo)}'
        assert next(f,None) is None
    opened[name]=(op,done)
    print(name,'checked',len(todo),'nodes',visits,'graph cuts',cuts,'closed',len(done),'additional',len(done-closed))
    closed.update(done)

def main():
    sha()
    r=inputs()
    closed=set()
    runs={}
    for name in ('round1','demo','hard','deep','three','last','pairs','fifty','final50','two','twoB','twoC'):one(name,r,closed,runs)
    import shards
    shards.check(r,closed,runs)
    one('mixed',r,closed,runs)
    one('mixedB',r,closed,runs)
    one('mixedC',r,closed,runs)
    old=184619
    print('New distinct exclusions',len(closed),'all exclusions',old+len(closed),'open',len(r)-len(closed))
    print('All',len(r)+old,'prior exclusions',old)
    remaining={i:q for i,q in r.items()if i not in closed}
    assert all(q[-1]>0 and q[2]+q[4]<=4 for q in remaining.values())
    for name,key in [('unit',2),('nonloop bound',3),('pair bound',4)]:
        print('Remaining by',name,sorted(Counter(q[key]for q in remaining.values()).items()))
    print('Remaining by sum',sorted(Counter(q[2]+q[4]for q in remaining.values()).items()))
    print('Minimum remaining balance',min(q[0]for q in remaining.values()))
    table='id balance original unit forced_nonloop forced_pair graph_fee best_root max_nodes\n'
    table+=''.join(' '.join(map(str,(i,*q)))+'\n' for i,q in remaining.items())
    if '--build' in sys.argv:P('pending.txt').write_text(table)
    else:assert table==P('pending.txt').read_text()
    print('No bound below 589 follows from this incomplete enumeration.')

if __name__=='__main__':main()
