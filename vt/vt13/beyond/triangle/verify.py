from pathlib import Path as P
from collections import Counter,defaultdict
import sys
assert __debug__
def verify():
    S={int(l.split()[0]):list(map(int,l.split()[1:]))for l in list(open('../thrust/pending.txt'))[1:]}
    assert len(S)==304637
    N={int(l.split()[0]):int(l.split()[1]) for l in open('count.log')}
    assert len(N)==28759 and all(0<=r[4]<=N.get(i,0)for i,r in S.items())
    new={int(l.split()[0]) for l in open('negative.txt')}
    opened=set(S);seen=set();cap={i:r[-1]for i,r in S.items()};anchor={}
    for name in ('kick','rush','ends','base','extra','last','level','ceil','single','deep','sweep','finish','extend','repair'):
        if '--partial' in sys.argv and not P(name+'.log').is_file():continue
        job=open(name+'.dat');n=int(next(job))
        jobs=[list(map(int,l.split())) for l in job]
        assert len(jobs)==n
        split=name in ('ends','last','finish','extend','repair')
        f=open(name+'.log')
        assert next(f).strip()=='Minimum low hole fee 9000000'
        assert next(f).strip()==f'target 3 margin 144462660 assignments 549064 first 0 stop {n} step 1 cap 0 depth 0'
        nodes=deep=success=z=cuts=0;groups=defaultdict(list)
        for row in f:
            if row.startswith('case '):
                i,m,v,w,u,a,b,c,g,*r,done=map(int,row.split()[1:])
                idx,budget,lower,*override=jobs[z]
                assert i==idx and m==S[i][0] and g==S[i][5] and lower<=N.get(i,0)
                assert i in S and v==anchor.setdefault(i,v)
                assert not a and not b and done in (0,1) and 0<w<=budget and 0<=c+u<=w
                assert done or w==budget
                if split:assert len(r)==4 and r[0]==(override[0] if override else z%64)
                else:assert not r
                cap[i]=max(cap[i],budget)
                groups[i].append((done,w,*r));z+=1
                success+=done;nodes+=w;cuts+=c;deep+=u
            elif row.startswith('stats '):
                expect=f'stats {z} done {success} over 0 root 0 nodes {nodes} deep {deep} leaves 0 live 0 open {z-success} seconds '
                assert row.startswith(expect)
            else:
                assert row.strip()==f'PART {success} of {n}' and n==z
                assert not next(f,None);break
        else:raise AssertionError('no footer')
        if name=='finish':copies=groups
        if name in ('extend','repair'):
            expected=[(i,k) for i,L in copies.items()for k,v in enumerate(L)if not v[0]]
            assert [(i,k)for i,m,t,k in jobs]==expected
            for i,L in groups.items():
                result=copies[i][:]
                for row in L:
                    assert not result[row[2]][0]
                    result[row[2]]=row
                groups[i]=result
                copies[i]=result
        closed=set()
        for i,L in groups.items():
            if split:
                assert len(L)==64 and [x[2] for x in L]==list(range(64))
                if not all(x[0] for x in L):
                    assert name in ('finish','extend','repair')
                    continue
                total=L[0][3];stem=L[0][5]
                for rank,(ok,w,k,t,kept,p) in enumerate(L):
                    assert k==rank and t==total and p==stem
                    assert kept==len(range(rank,total,64))
                assert sum(x[4] for x in L)==total
                if i==547807:assert sum(x[1]for x in L)-63*stem==491897045
            else:assert len(L)==1
            if all(x[0]for x in L):closed.add(i)
        print(name,'jobs',n,'nodes',nodes,'graph prunes',cuts,'closed',len(closed),'additional',len(opened&closed))
        opened-=closed;seen.update(groups)
    print('Newly forced 6282 closed',len(new-opened),'remaining',len(new&opened))
    print('Minimum among closed',sorted(Counter(N.get(i,0)for i in S if i not in opened).items()))
    print('Opened by j and minimum',sorted(Counter((S[i][2],N.get(i,0))for i in opened).items()))
    print('Lowest remaining balance',min(S[i][0]for i in opened))
    print('New closed',len(S)-len(opened),'total closed',549064-len(opened),'pending',len(opened))
    assert not any(N.get(i,0)>1 or (S[i][2]>=3 and N.get(i,0))for i in opened)
    out='id balance original unit forced_nonloop forced_pair graph_fee best_root max_nodes local_minimum\n'
    out+=''.join(' '.join(map(str,[i,*r[:-1],cap[i],N.get(i,0)]))+'\n'for i,r in S.items()if i in opened)
    if '--partial' in sys.argv:return
    if '--write' in sys.argv:P('pending.txt').write_text(out)
    else:assert P('pending.txt').read_text()==out
if __name__=='__main__':verify()
