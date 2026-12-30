"""Regenerate actual Lean data, then independently verify the archive using insertion and exact prices."""
from pathlib import Path
import tempfile,subprocess,hashlib,sys,re,shutil,json
from collections import Counter
if not __debug__:raise SystemExit('enable Python assertions')
root=Path(__file__).resolve().parent.parent
L=root/'linked';R=root/'recovery';V=root.parent
with tempfile.TemporaryDirectory()as tmp:
    t=Path(tmp)
    (t/'localcheck').mkdir()
    for source in ['recovery','stage']:
        (t/source).symlink_to(V if source=='stage' else R,target_is_directory=True)
    shutil.copy2(L/'recordgen.py',t/'localcheck')
    p=subprocess.run([sys.executable,'-B',t/'localcheck/recordgen.py'],capture_output=True,text=True,check=True)
    for s in (t/'localcheck').glob('*.lean'):
        assert s.read_bytes()==(L/s.name).read_bytes(),s.name
    assert p.stdout==(L/'recordgen.log').read_text()
    print('Regenerated tables, record lists, theorem parameters and index verified')
N=8192;M=4096
D=[set()for _ in range(N)]
for y in range(M):
    s=format(y,'012b')
    X={int(s[:i]+b+s[i:],2) for b in '01' for i in range(13)}
    assert len(X)==14
    for x in X:D[x].add(y)
raw=set();ids=Counter()
for h,src in enumerate([V/'vt/vt13/beyond/audit_two.log',V/'finish589/509608.log',V/'finish589/534269.log']):
    data=src.read_text().splitlines();expected=[368,28,47][h]
    if h:
        [case]=[s.split() for s in data if s.startswith('case ')]
        assert case[1]==src.stem and int(case[6])==expected and case[7]=='0' and case[15]=='1'
        assert data[-1]=='PART 1 of 1'
    else:
        assert data[-1].startswith('total 197405987959 cores 368 seconds ')
    for s in data:
        if not s.startswith('WIT ' if h else 'core '):continue
        if h:assert s.split()[1]==src.stem
        vals=list(map(int,s.split()[4 if h else 1:]))
        W=tuple(sorted(x for x in vals if x<N));U=[x-N for x in vals if x>=N]
        assert W not in raw and all(0<=x<N and x.bit_count()<=4 for x in W)
        covered=set().union(*(D[x]for x in W))
        assert len(covered)==sum(len(D[x]) for x in W)
        assert {y for y in range(M)if y.bit_count()<=3}-covered==set(U) and len(U)==len(set(U))
        raw.add(W);ids[h]+=1
    assert ids[h]==expected
loaded=set();hist=Counter();groups=Counter()
for mod in sorted(L.glob('RecordT*.lean')):
    src=mod.read_text()
    def packed(name,n):
        [z]=re.findall('^private def '+name+r' .*? := \(\((0x[0-9a-f]+) : ℕ\)',src,re.M)
        x=int(z,16)
        assert x.bit_length()<=32*n
        return [(x>>(32*i))%2**32 for i in range(n)]
    p=packed('p',M);f=packed('extra',N)
    [val]=re.findall(r'apply Record13.cost p extra (\d+) (\d+)',src)
    a,B=map(int,val);assert sum(p)==B and a>0
    assert all(sum(p[y]for y in d)>=a+f[x] for x,d in enumerate(D))
    for family,data in re.findall(r'private def part([a-zA-Z0-9]+) : List \(List ℕ\) := (\[.*?\]\])',src,re.S):
        for row in json.loads(data):
            w=tuple(row)
            assert w in raw and w not in loaded and w==tuple(sorted(set(w)))
            loaded.add(w)
            value=B-sum(f[x]for x in w)
            assert 0<=value<587*a
            if family.startswith('WitA'):assert value<585*a
            hist[value//a]+=1
            groups['WitA' if family.startswith('WitA')else 'WitB' if family.startswith('WitB')else 'Low']+=1
assert loaded==raw and groups=={'WitA':28,'WitB':47,'Low':368}
print('PASS',len(raw),'distinct input sets; cardinality upper bounds',sorted(hist.items()))
