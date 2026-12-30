from pathlib import Path
from collections import Counter
D=Path(__file__).resolve().parent
assert __debug__
old=D.parent/'vt/vt13/beyond/thrust/units.txt'
opened={int(s.split()[0])for s in old.read_text().splitlines()}
assert len(opened)==364445
targets=sorted(set(range(549064))-opened)
completed=set();nodes=0
for lap,size in [('first',350000),('second',10**11)]:
    ids=list(map(int,(D/(lap+'.ids')).read_text().split()))
    assert ids==targets
    log=(D/('repeat-'+lap+'.log')).read_text().splitlines()
    assert log[0]=='Minimum low hole fee 9000000'
    assert log[1]==f'target 3 margin 144462660 assignments 549064 first 0 stop {len(ids)} step 1 cap 0 depth 0'
    todo=[];n=deep=0;k=total=0
    for row in log[2:-1]:
        if row.startswith('stats '):
            a=row.split()
            assert list(map(int,[a[j]for j in (1,3,9,11,13,15,17)]))==[k,n,total,deep,0,0,k-n]
            continue
        assert row.startswith('case ')
        t=list(map(int,row.split()[1:]))
        assert len(t)==18 and t[0]==ids[k] and not t[5] and not t[6] and t[14] in (0,1)
        assert 0<=t[3]<=size and t[0] not in completed
        if t[14]:completed.add(t[0]);n+=1
        else:
            assert t[3]==size
            todo.append(t[0])
        total+=t[3];deep+=t[4];k+=1
    assert len(ids)==k and log[-1]==f'PART {n} of {k}' and log[-2].startswith('stats ')
    print(lap,'checked',k,'closed',n,'capped',len(todo),'nodes',total)
    targets=todo;nodes+=total
assert not targets and len(completed)==184619 and not completed&opened and nodes==22462235305
print('PASS first stage rechecked without the local minima,',nodes,'visits including caps')
