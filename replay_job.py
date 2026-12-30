"""Build and re-run one of the actual post-handoff batches. Linux AVX-512 + GCC."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib,os,sys,subprocess
if not __debug__:raise SystemExit('assertions required')
home=Path(__file__).resolve().parent
R=home/'vt/atlas/joined589/round20'
sys.path.insert(0,str(R))
from review import merge
allowed=[line.split()[0] for line in (home/'finish589/current/logs.tsv').read_text().splitlines()[1:]]
if len(sys.argv)!=2 or sys.argv[1] not in allowed:
    raise SystemExit('Choose a group from finish589/current/logs.tsv. For example '+allowed[-1])
g=sys.argv[1]
mode='vertices' if g.startswith('logs/') else 'woven'
b=home/'vt/vt13/beyond'
job=home/'followup'/(g+'.dat')
log=home/'followup'/(g+'.log')
inp=b/'axis/o.090-589.dat'
fan=b/'cut/o.090-fan.dat'
def cases(f):
    return sorted(s for s in f.read_text().splitlines() if s.startswith(('case ','WIT ')))
with TemporaryDirectory() as tmp:
    prog=Path(tmp)/mode
    subprocess.run(['g++','-std=c++17','-O3','-march=native','-fopenmp','-DFAST=1','-DCUT2=1','-DBETA=0','-I../..','-I../../../../beyond/forge','-DSCOPE=2',mode+'.cpp','-o',prog],cwd=R/'ops',check=True)
    print(mode,hashlib.sha256(prog.read_bytes()).hexdigest(),flush=True)
    replay=Path(tmp)/'replay.log'
    with replay.open('xb')as out,inp.open('rb')as ip:
        subprocess.run([prog,'3',fan,'0','0',job],cwd=R,env=dict(os.environ,OMP_NUM_THREADS=os.getenv('OMP_NUM_THREADS','1'),OMP_DYNAMIC='FALSE'),check=True,stdin=ip,stdout=out)
    T=merge.baseline()
    assert merge.scan(job,replay,T)==merge.scan(job,log,T)
    assert cases(replay)==cases(log)
    print('PASS',g,'case/WIT records including node and completion counts')
