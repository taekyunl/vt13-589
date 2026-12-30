"""Recheck arithmetic, branch accounting, recorded covers and their witnesses.
Run from the archive root with Python >=3.10 and assertions on.
This does not replay the main DFS. See README.md for the scope of each test.
"""
from pathlib import Path
from collections import Counter
import sys,hashlib,os,subprocess,json
if not __debug__:raise SystemExit('Please remove -O')
base=Path(__file__).resolve().parent
os.chdir(base)
R=base/'vt/atlas/joined589/round20'
D=base/'finish589'
S=D/'small'
V=base/'vt/vt13'
sys.path.insert(0,str(R))
from review import merge
def digest(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def unpack(s):
    k,*parts=s.split()
    return k,list(map(int,parts))
def checksmall():
    def erase(x):
        out=set()
        for j in range(13):
            lower=(1<<j)-1
            out.add(((x>>(j+1))<<j)|(x&lower))
        return out
    inputs={int(row.split()[0]):[int(x)for x in row.split()[1:]] for row in (S/'together.txt').read_text().splitlines()}
    assert len(inputs)==28759
    old={int(row.split()[0]):[int(x) for x in row.split()[4:] if int(x)<8192] for row in (V/'beyond/thrust/units.txt').read_text().splitlines() if int(row.split()[0]) in inputs}
    assert inputs==old
    out={};pairs={y for y in range(4096)if y.bit_count()==2}
    for row in (S/'count.log').read_text().splitlines():
        i,k,n,*labels=map(int,row.split())
        assert i not in out and 1<=k<=3 and n>0
        used=set()
        for x in inputs[i]:
            assert 0<=x<8192 and x.bit_count()==2 and x not in (5,5120)
            a=erase(x)
            assert used.isdisjoint(a)
            used.update(a)
        for x in labels:
            if x>=8192:continue
            assert x>=0 and x.bit_count()==3 and x not in (11,6656)
            a=erase(x)
            assert used.isdisjoint(a)
            used.update(a)
        h=[x-8192 for x in labels if x>=8192]
        assert len(h)==len(set(h))==k and pairs-used==set(h)
        out[i]=k
    assert out.keys()==inputs.keys() and Counter(out.values())=={1:28527,2:190,3:42}
    assert digest(S/'count.log')==digest(V/'beyond/triangle/count.log')
    print('Reconstructed prefix IDs and feasible minimum witnesses',len(out),flush=True)
    return out
def readcases(p):
    return {int(l.split()[1]):l for l in p.read_text().splitlines() if l.startswith('case ')}
def stage():
    subprocess.run([sys.executable,'-B',D/'verify_first.py'],check=True)
    minimum=checksmall()
    pending=merge.baseline()
    assert all(minimum.get(i,0)==r[-1]for i,r in pending.items())
    assert digest('snapshot/pending-39598.txt')=='0c20b388798a3fdfc6640df68370307b8203a2ac601a5216ee7fed17727c7149'
    assert digest('snapshot/closed-82671.txt')=='0e6a6e135f3c0c20317cf78acea168f4acd6265b5f34f85e28cd238af12414d2'
    assert digest('snapshot/pairs.txt')=='b598b226cc79d62c97d3b14a6a10bebc38198d2cdeb1ec6936e32ad346a6e669'
    done=set();caps={i:r[-2]for i,r in pending.items()};leaves={};nodes=0
    for line in Path('snapshot/pairs.txt').read_text().splitlines():
        a,b=[R/p for p in line.split('=')]
        task,closed,n=merge.scan(a,b,pending)
        assert closed.isdisjoint(done)
        done.update(closed);nodes+=n
        for i in task.keys()-closed:caps[i]=max(caps[i],task[i])
        for i,v in readcases(b).items():
            if i in closed and int(v.split()[6]):leaves[i]=v
    start={i:(*r[:-2],caps[i],r[-1]) for i,r in pending.items() if i not in done}
    assert done==set(map(int,Path('snapshot/closed-82671.txt').read_text().split())) and len(done)==82671
    assert start=={int(s.split()[0]):tuple(map(int,s.split())) for s in Path('snapshot/pending-39598.txt').read_text().splitlines()[1:]}
    assert len(start)==39598
    print('122269 to 39598 PASS',nodes,'nodes',flush=True)
    if '--history-only' in sys.argv:return
    summary=json.loads((D/'current/summary.json').read_text())
    extra=set();groups=set();newnodes=0;entries=[];cost=Counter();limits=Counter()
    for l in (D/'current/logs.tsv').read_text().splitlines()[1:]:
        key,t,c,n,w,h1,h2=l.split()
        assert key not in groups
        groups.add(key)
        a=Path('followup',key+'.dat');b=Path('followup',key+'.log')
        assert digest(a)==h1 and digest(b)==h2
        task,closed,total=merge.scan(a,b,start)
        assert (len(task),len(closed),total)==tuple(map(int,[t,c,n]))
        assert closed.isdisjoint(extra)
        extra.update(closed);newnodes+=total
        low=0
        for i,v in readcases(b).items():
            nums=unpack(v)[1]
            low+=nums[5]
            assert task[i]>start[i][-2]
            if i in closed:
                cost[i]=nums[3]
                if nums[5]:leaves[i]=v
            else:limits[i]=max(limits[i],task[i])
            entries.append((i,nums[14],nums[3],nums[5],task[i],key))
        assert low==int(w)
    assert extra==start.keys()
    assert len(extra)==summary['since_handoff'] and len(groups)==summary['logs']
    assert newnodes==summary['nodes_since_handoff'] and summary['remaining']==0
    assert summary['completed']==len(extra)+len(done)+426795==549064
    assert done|extra==pending.keys() and done.isdisjoint(extra)
    assert set(map(int,(D/'current/closed.txt').read_text().split()))==pending.keys()
    assert (D/'current/pending.txt').read_text().splitlines()==[merge.HEADER]
    assert ['\t'.join(map(str,r)) for r in sorted(entries)]==(D/'current/cases.tsv').read_text().splitlines()[1:]
    print('39598 to 0 PASS',newnodes,'nodes in',len(groups),'groups',len(entries),'attempts')
    print('Largest completed trees since handoff',cost.most_common(3))
    print('All final-round IDs with low covers',sorted(leaves),flush=True)
    names=[]
    for i,row in sorted(leaves.items()):
        f=D/(str(i)+'.log')
        assert readcases(f)=={i:row}
        witnesses=[s for s in f.read_text().splitlines() if s.startswith('WIT ')]
        assert len(witnesses)==int(row.split()[6]) and all(int(s.split()[1])==i for s in witnesses)
        names.append(f)
    subprocess.run([sys.executable,'-B',D/'verify589.py','vt',*names],check=True)
    subprocess.run([sys.executable,'-B',D/'prefix_price.py','vt'],check=True)
    assert (S/'audit_two.log').read_bytes()==(V/'beyond/audit_two.log').read_bytes()
    def cores(f):
        rows=f.read_text().splitlines()
        assert rows[-1].startswith('total 197405987959 cores 368 seconds ')
        vals=sorted(s for s in rows if s.startswith('core '))
        assert len(vals)==len(set(vals))==368
        return vals
    assert cores(S/'audit_two.log')==cores(S/'replay.log')
    assert 'PASS 28759 positive minima replayed exactly' in (S/'check.log').read_text()
    targets={p.stem:p for p in list((base/'vt/uniform').glob('*.lean'))+[D/'Bound589.lean']}
    for s in (D/'build-report/sources.sha256').read_text().splitlines():
        h,n=s.split()
        assert digest(targets[Path(n).stem])==h
    assert len(targets)==118
    assert 'LEAN REPLAY PASS 118' in (D/'clean.log').read_text()
    assert {s.split()[1]for s in (D/'build-report/replay.log').read_text().splitlines() if s.startswith('replaying ')}==targets.keys()
    print('Small-end replay and Lean source records PASS')
def main():
    if Path('SHA256SUMS').is_file():
        for l in Path('SHA256SUMS').read_text().splitlines():
            h,f=l.split('  ',1)
            assert h==digest(f),f
    stage()
    for a in [['check_cores.py'],['check_one.py','one-all.log'],['independent/check_perfect.py'],['beyond/check_two.py']]:
        subprocess.run([sys.executable,'-B',*a],cwd=V,check=True)
    if '--full' in sys.argv:
        subprocess.run([sys.executable,'-B',D/'lineage.py',base/'vt'],check=True)
        subprocess.run(['sh','review/profiles.sh'],check=True,cwd=R)
    print('PASS saved records and integer checks. The exhaustive traversal is external to Lean.')
if __name__=='__main__':main()
