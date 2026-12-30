"""Rebuild in a fresh directory with Lean on PATH and an existing Mathlib on LEAN_PATH."""
from pathlib import Path
import argparse, hashlib, os, re, subprocess, tempfile
R = Path(__file__).resolve().parent
def order():
    files = sorted((R/'lean').rglob('*.lean'))
    by_name = {f.stem:f for f in files}
    if len(by_name)!=len(files):
        raise ValueError('duplicate module name')
    state = {}
    def visit(k):
        if state.get(k)==1:
            raise ValueError('import cycle: '+k)
        if state.get(k)==2:
            return
        state[k]=1
        f=by_name[k]
        for child in re.findall(r'^import\s+(\S+)',f.read_text(),re.M):
            if child.split('.')[0]!='Mathlib':
                yield from visit(child)
        state[k]=2
        yield f
    for k in sorted(by_name):
        yield from visit(k)
def main():
    p=argparse.ArgumentParser()
    p.add_argument('--order-only',action='store_true')
    p.add_argument('--historical',action='store_true',help='Restrict to sources matching the recorded cold build.')
    opt=p.parse_args()
    files=list(order())
    if opt.historical:
        expected=dict(tuple(l.split('  ',1)[::-1]) for l in (R/'cold.sha256').read_text().splitlines())
        files=[f for f in files if str(f.relative_to(R)) in expected]
        if len(files)!=len(expected) or any(hashlib.sha256(f.read_bytes()).hexdigest()!=expected[str(f.relative_to(R))] for f in files):
            raise ValueError('input hashes do not match')
        ns={f.stem for f in files}
        for f in files:
            for k in re.findall(r'^import\s+(\S+)',f.read_text(),re.M):
                if k.split('.')[0]!='Mathlib' and k not in ns:
                    raise ValueError('dependency outside the historical build: '+k)
    print(len(files),'modules')
    if opt.order_only:
        return
    subprocess.run(['lean','--version'],check=True)
    with tempfile.TemporaryDirectory() as d:
        env=dict(os.environ, LEAN_PATH=d+os.pathsep+os.environ['LEAN_PATH'])
        for f in files:
            print(f.relative_to(R),flush=True)
            subprocess.run(['lean','-j1','-DautoImplicit=false','-DwarningAsError=true','-o',str(Path(d)/(f.stem+'.olean')),f.name],env=env,cwd=f.parent,check=True)
if __name__=='__main__':
    main()
