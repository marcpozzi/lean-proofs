"""Run via lake env .venv/bin/python from the project root.
Require the full source closure of the headline receipt. Use no project oleans."""
import concurrent.futures as futures
import hashlib, json, os, re, subprocess, tempfile
from pathlib import Path

lab=Path(__file__).resolve().parent
files={}
for gate in ['gate']:
    d=json.loads((lab/f'{gate}.json').read_text())
    assert d['passed'] and set(d['axioms']) <= {'propext','Quot.sound','Classical.choice'}
    for file,sha in d['file_hashes'].items():
        assert files.setdefault(file,sha)==sha

def check():
    for f,h in files.items():
        assert hashlib.sha256(Path(f).read_bytes()).hexdigest()==h, f
check()
deps={f:{i.replace('.','/')+'.lean' for i in re.findall(r'^import (MathDiscovery\.[\w.]+)',Path(f).read_text(),re.M)} for f in files}
assert all(ds<=files.keys() for ds in deps.values())
with tempfile.TemporaryDirectory(prefix='.check-',dir=lab) as tmp:
    dst=Path(tmp)
    (dst/'MathDiscovery').mkdir()
    env=dict(os.environ)
    paths=[p for p in env['LEAN_PATH'].split(os.pathsep) if p and Path(p).resolve()!=(Path.cwd()/'.lake/build/lib/lean').resolve()]
    env['LEAN_PATH']=os.pathsep.join([tmp]+paths)
    def run(f):
        (dst/f).parent.mkdir(exist_ok=True,parents=True)
        cmd=['lean','-j2','-o',str((dst/f).with_suffix('.olean')),f]
        out=subprocess.run(cmd,capture_output=True,text=True,env=env)
        print(f, out.returncode, out.stdout.strip(),out.stderr.strip(),flush=True)
        out.check_returncode()
    with futures.ThreadPoolExecutor(3) as pool:
        done=set()
        while done!=files.keys():
            front=sorted(f for f in files.keys()-done if deps[f]<=done)
            if not front:raise ValueError(files.keys()-done)
            list(pool.map(run,front))
            done.update(front)
    check()
    source='import '+d['module']+'\n#print axioms '+d['declaration']+'\n'
    out=subprocess.run(['lean','--stdin'],env=env,input=source,capture_output=True,text=True,check=True).stdout
    print(out)
    assert ' '.join(out.split()).count('[propext, Classical.choice, Quot.sound]')==1
    print('PASS',len(done),'distinct modules, source hashes matched before and after')
