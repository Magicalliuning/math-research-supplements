"""Build one of four independent developments with the installed Lean toolchain."""
import os, argparse, tempfile, subprocess, re
from pathlib import Path
choices=['forests','chessboard','integer-blocks','shadows']
p=argparse.ArgumentParser()
p.add_argument('project',nargs='?',choices=choices)
p.add_argument('--order-only',action='store_true')
a=p.parse_args()
if not a.order_only and not a.project:
    p.error('choose a project')
for name in ([a.project] if a.project else choices):
    src=Path(__file__).resolve().parent/name
    files={f.stem:f for f in sorted(src.glob('*.lean'))}
    seen,active=set(),set()
    out=[]
    def visit(k):
        if k in seen:return
        if k in active:raise ValueError('cycle at '+k)
        active.add(k)
        for dep in re.findall(r'^import\s+(\S+)', files[k].read_text(),re.M):
            if dep.split('.')[0]!='Mathlib':visit(dep)
        out.append(k)
        active.remove(k)
        seen.add(k)
    for m in files:visit(m)
    print(name,len(out),'modules')
    if a.order_only:continue
    with tempfile.TemporaryDirectory() as d:
        env=dict(os.environ,LEAN_PATH=d+os.pathsep+os.environ['LEAN_PATH'])
        for m in out:
            subprocess.run(['lean','-j1','-o',str(Path(d)/(m+'.olean')),files[m].name],cwd=src,env=env,check=True)
