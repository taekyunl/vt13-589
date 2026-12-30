"""Build the full non-Mathlib import graph from sources in a fresh temporary directory."""
from pathlib import Path
import hashlib,os,sys,re,subprocess,shutil,tempfile,concurrent.futures as cf
if not __debug__:raise SystemExit("assertions disabled")
here=Path(__file__).resolve().parent
pool=here.parent/'vt/uniform'
sources={};dep={}
def add(n):
    if n=='Mathlib' or n in sources:return
    assert re.fullmatch(r'[a-zA-Z0-9_]+',n)
    p=next(d/(n+'.lean')for d in [here,here/'linked',here/'layer3',pool]if(d/(n+'.lean')).is_file())
    sources[n]=p
    dep[n]={s for line in re.findall('^import (.*)$',p.read_text(),re.M)for s in line.split() if s!='Mathlib'}
    for t in sorted(dep[n]):add(t)
add('Project589')
add('Fixed67')
add('Fixed72')
add('PrefixRecord')
add('LayerPrice')
assert len(dep)==138
if __name__=='__main__':
    ver=subprocess.check_output(['lean','--version'],text=True).strip()
    print(ver,flush=True)
    assert '4.31.0' in ver
    out=here/'integration-report'
    out.mkdir(exist_ok=True)
    (out/'sources.sha256').write_text(''.join(hashlib.sha256(sources[k].read_bytes()).hexdigest()+'  '+k+'.lean\n' for k in sorted(sources)))
    with tempfile.TemporaryDirectory()as tmp:
        root=Path(tmp)
        for p in sources.values():shutil.copyfile(p,root/p.name)
        env=dict(os.environ,LEAN_PATH=tmp+':'+os.environ['LEAN_PATH'],LEAN_NUM_THREADS='1')
        def do(n):
            with (out/(n+'.log')).open('w')as f:
                subprocess.run(['lean','-j1','-o',n+'.olean',n+'.lean'],cwd=root,env=env,check=True,stdout=f,stderr=subprocess.STDOUT)
            log=(out/(n+'.log')).read_text()
            assert 'sorryAx' not in log and "declaration uses 'sorry'" not in log
        with cf.ThreadPoolExecutor(max_workers=4)as ex:
            done=set();todo=set(dep);running={}
            while todo or running:
                for n in sorted(todo):
                    if dep[n]<=done:
                        running[ex.submit(do,n)]=n;todo.remove(n)
                assert running
                for f in cf.wait(running,return_when=cf.FIRST_COMPLETED)[0]:
                    f.result();n=running.pop(f);done.add(n);print('BUILD',len(done),n,flush=True)
        for n in ['Bound589','Fixed54','Fixed67','Fixed72','Project589','PrefixRecord','LayerPrice']:print((out/(n+'.log')).read_text(),flush=True)
        with (out/'replay.log').open('w')as f:
            subprocess.run(['leanchecker','--verbose']+sorted(dep),cwd=root,env=env,check=True,stdout=f,stderr=subprocess.STDOUT)
        replay=set(re.findall('^replaying (.+)$',(out/'replay.log').read_text(),re.M))
        assert replay==done
        print('LEAN REPLAY PASS',len(replay),flush=True)
