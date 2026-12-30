"""Read the archived transcripts and generate concrete kernel tests for the stated records."""
from pathlib import Path
from collections import defaultdict,Counter
import json,re,sys
here=Path(__file__).resolve().parent
R=here.parent/'recovery'
S=here.parent/'stage'
if not __debug__:raise SystemExit('assertions required')
def erase(x):
    return {(x%(1<<i))|((x>>(i+1))<<i) for i in range(13)}
D=list(map(erase,range(8192)))
Y={y for y in range(4096)if y.bit_count()<=3}
def reverse(x,n=13):return int(f'{x:0{n}b}'[::-1],2)
def residue(x):return sum(i+1 for i in range(13)if x>>i&1)%14
def read():
    rows=defaultdict(list)
    occ=Counter()
    for h,name in enumerate([S/'vt/vt13/beyond/audit_two.log',S/'finish589/509608.log',S/'finish589/534269.log']):
        for s in name.read_text().splitlines():
            if not s.startswith('WIT ' if h else 'core '):continue
            raw=list(map(int,s.split()[4 if h else 1:]))
            C=sorted(x for x in raw if x<8192)
            U=[x-8192 for x in raw if x>=8192]
            assert C and all(0<=x<8192 and x.bit_count()<=4 for x in C)
            seen=set().union(*(D[x]for x in C))
            assert len(seen)==sum(len(D[x])for x in C) and len(U)==len(set(U)) and Y-seen==set(U)
            t=Counter(map(residue,C)).most_common(1)[0][0]
            name1='WitA' if h==1 else 'WitB' if h==2 else 'Low'+str(t)
            rows[name1].append(C);occ[h]+=1
    assert occ=={0:368,1:28,2:47}
    assert len({tuple(c)for lst in rows.values()for c in lst})==443
    return rows
def packed(values):
    assert all(type(q)==int and 0<=q<2**32 for q in values)
    return hex(sum(w<<(32*i)for i,w in enumerate(values)))
def literal(z):return '['+','.join(map(str,z))+']'
def make(t,cases):
    file=R/'joint-main-0.json' if t==0 else R/'families'/f'c{min(t,14-t)}.json'
    obj=json.loads(file.read_text())
    assert not obj['cl'] and not obj['fan']
    a=obj['a'];b=obj['B'];p=obj['p']
    assert len(p)==4096 and sum(p)==b and a>0
    if t>7:p=[p[reverse(y,12)]for y in range(4096)]
    pay=[sum(p[y]for y in X)for X in D]
    assert min(pay)==a
    use={x for rows in cases.values()for row in rows for x in row}
    marks=[v-a if x in use else 0 for x,v in enumerate(pay)]
    label=f'RecordT{t}'
    start=f'''import CoverList
namespace VT.{label}
open Del Finset VT.Record13
set_option maxHeartbeats 700000000
set_option maxRecDepth 65536
set_option linter.style.longLine false

private def p (x : Word) := (({packed(p)} : ℕ) >>> (32 * bits x)) % 4294967296
private def extra (n : ℕ) := (({packed(marks)} : ℕ) >>> (32 * n)) % 4294967296
theorem packing {{C : Finset Word}} (L : C ⊆ words Bool 13) (H : Correct C) :
    C.card*{a} + (∑ i ∈ C.image bits, extra i) ≤ {b} := by
  apply Record13.cost p extra {a} {b} _ _ L H
  · decide +kernel
  · decide +kernel
'''
    names=[]
    for family,records in cases.items():
        values=[b-sum(marks[x]for x in c)for c in records]
        cap=max(values)//a
        print(family,len(values),t,min(values),max(values),a,cap,(cap+1)*a-max(values),flush=True)
        assert cap<=586
        name='list'+family
        chunks=[]
        for j in range(0,len(records),12):
            chunk=records[j:j+12]
            v='part'+family+str(j)
            chunks.append(v)
            start+=f'private def {v} : List (List ℕ) := ['+',\n'.join(map(literal,chunk))+']\n'
        start+=f'def {name} := '+' ++ '.join(chunks)+'\n'
        start+=f'''theorem length{family} : {name}.length = {len(records)} := by decide +kernel
theorem cap{family} {{C : Finset Word}} (L : C ⊆ words Bool 13) (H : Correct C)
    (r : covers {name} C) : C.card ≤ {cap} := by
  apply Record13.close (packing L H) {cap} {name} _ r
  decide +kernel
theorem u{family} : ∀ C ⊆ words Bool 13, Correct C → covers {name} C → C.card ≤ 586 :=
  fun _ l h r => (cap{family} l h r).trans (by decide)
#print axioms cap{family}
'''
        names.append((f'{label}.{name}',f'{label}.u{family}'))
    start+=f'end VT.{label}\n'
    (here/(label+'.lean')).write_text(start)
    return names
def run():
    rows=read();parts=defaultdict(dict)
    for k,l in rows.items():
        t=2 if k=='WitA' else 0 if k=='WitB' else int(k[3:])
        parts[t][k]=l
    info=[];imports=[]
    for t in sorted(parts):
        info.extend(make(t,parts[t]))
        imports.append(f'import RecordT{t}')
    s='\n'.join(imports)+'''
namespace VT.Record13
open Finset Del
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
'''
    decl=info[0][0];lemma=info[0][1]
    for n,t in info[1:]:
        decl=f'({decl} ++ {n})'
        lemma=f'(Record13.append {lemma} {t})'
    s+=f'''
def archive := {decl}
theorem count_archive : archive.length = 443 := by decide +kernel
theorem recorded : ∀ C ⊆ words Bool 13, Correct C → covers archive C → C.card ≤ 586 :=
  {lemma}

theorem monotone {{C W : Finset Word}} (sub : W ⊆ C) {{book : List (List ℕ)}}
    (m : covers book W) : covers book C := by
  obtain ⟨r,h,u⟩ := m
  exact ⟨r,h,fun i hi => (image_mono bits sub) (u i hi)⟩

#print axioms count_archive
#print axioms recorded
end VT.Record13
'''
    (here/'RecordArchive.lean').write_text(s)
if __name__=='__main__':run()
