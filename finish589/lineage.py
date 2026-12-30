"""Replay historical ledger checks on scratch copies. Does not re-run DFS."""
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil,sys,hashlib,subprocess,time,os
root=Path(__file__).resolve().parents[3]
if len(sys.argv)>1:root=Path(sys.argv[1]).resolve()
assert __debug__ and (root/'vt13/beyond').is_dir()
tasks=[('vt13/beyond/'+name,entry) for name,entry in [
 ('cut','verify'),('span','verify'),('thrust','verify'),('thrust','alpha'),('triangle','audit'),('triangle','verify'),('forge','verify')]]
tasks.extend(('atlas/'+k+'589','audit' if k!='cut' else 'audit_ledger') for k in ('cut','joint','couple','recent','frontier','joined'))
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
with TemporaryDirectory() as d:
    dst=Path(d)
    shutil.copytree(root/'vt13',dst/'vt13',ignore=shutil.ignore_patterns('__pycache__'))
    for rel,entry in tasks:
        if not (dst/rel).exists():
            shutil.copytree(root/rel,dst/rel,ignore=shutil.ignore_patterns('__pycache__','finish589'))
    errors=[]
    for rel,entry in tasks:
        print('START',rel,entry,flush=True)
        a=dst/rel
        t=time.time()
        p=subprocess.run([sys.executable,'-B',entry+'.py'],cwd=a,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        print(p.stdout[-1800:],flush=True)
        s=a/'pending.txt';score=''
        if s.is_file():
            assert s.read_bytes()==(root/rel/'pending.txt').read_bytes()
            score=f'{len(s.read_bytes().splitlines())-1} IDs sha256 {sha(s)}'
        if p.returncode!=0:errors.append((rel,entry))
        print('RESULT',rel,entry,p.returncode,score,'time',round(time.time()-t,2),flush=True)
    print('failed',errors,flush=True)
    assert not errors
