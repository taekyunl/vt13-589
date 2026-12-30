"""Additional checks on the numerical bridge and the smaller independent end search."""
from pathlib import Path
from collections import Counter
import os,subprocess,sys,tempfile,hashlib,re
if not __debug__:raise SystemExit("enable assertions")
base=Path(__file__).resolve().parent
os.chdir(base)
F=base/'finish589'
def call(*args,cwd=base):
    subprocess.run([sys.executable,'-B',*args],cwd=cwd,check=True)
call(F/'linked/validate.py')
q=F/'layer3'
call(q/'check.py','3')
call(q/'verify.py',cwd=q/'certificates')
with tempfile.TemporaryDirectory()as tmp:
    call(q/'create.py',base/'vt/atlas/joined589/round20/ops',cwd=tmp)
    assert (Path(tmp)/'pure.cpp').read_bytes()==(q/'pure.cpp').read_bytes()
for m in ['linked','layer3']:
    p=F/m
    s=(p/('linked.log'if m=='linked'else 'replay.log')).read_text()
    assert set(re.findall('^replaying (.+)$',s,re.M))=={n.stem for n in p.glob('*.lean')}
    assert not re.search('error:|sorryAx',s)
    if m=='linked':assert 'REPLAY LINKED PASS' in s
if (F/'integration.log').exists():
    sys.path.insert(0,str(F))
    import integrate
    Q=F/'integration-report'
    s=(F/'integration.log').read_text()
    assert 'LEAN REPLAY PASS 138' in s and 'sorryAx' not in s
    assert set(re.findall('^replaying (.+)$',(Q/'replay.log').read_text(),re.M))==set(integrate.sources)
    assert (Q/'sources.sha256').read_text()==''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+k+'.lean\n' for k,p in sorted(integrate.sources.items()))
    print('Integrated Lean build and replay verified for all 138 project modules.')
if (F/'special.log').exists():
    cases={};full=False;cert=Counter()
    for line in (F/'special.log').read_text().splitlines():
        if line.startswith('case '):
            a=list(map(int,line.split()[1:]));assert len(a)==18 and a[0] not in cases and a[14]==1 and not a[6]
            cases[a[0]]=a
        elif line.startswith('WIT '):
            row=list(map(int,line.split()[1:]));cert[row[0],tuple(sorted(row[3:]))]+=1
        elif line.startswith('PART '):full=(line=='PART 6 of 6')
        else:assert not line.startswith('CAND ')
    assert full and set(cases)=={509608,534269,548518,548740,547124,530247}
    assert len(cases)==6 and sum(a[3] for a in cases.values())==38921953813
    assert set(map(int,(F/'special.ids').read_text().split()))==set(cases)
    assert 'replay 6 closed 6 protected 0 capped 0 nodes 38921953813 covers 75' in (F/'special.run').read_text()
    expected=Counter()
    for n in (509608,534269):
        for line in (F/(str(n)+'.log')).read_text().splitlines():
            if line.startswith('WIT '):expected[n,tuple(sorted(map(int,line.split()[4:])))] += 1
    assert expected==cert and len(cert)==75
    print('Selected six-branch replay with local minima zero agrees on all 75 records.')
print('PASS arithmetic and saved transcripts. No claim of a kernel-verified traversal.')
