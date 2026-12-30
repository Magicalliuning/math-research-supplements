"""Build only the transitive imports of the requested theorem from source.
Call with lake env python3 replay.py path/to/open-math-agents TargetModule.
Provide missing reduction sources under --extra if they are pending on GitHub.
"""
from pathlib import Path
import argparse, os, re, shutil, subprocess, tempfile
here=Path(__file__).resolve().parent
def main():
 p=argparse.ArgumentParser(description=__doc__)
 p.add_argument('repository',type=Path)
 p.add_argument('target',nargs='+')
 p.add_argument('--extra',type=Path)
 p.add_argument('--kernel-all',action='store_true')
 opt=p.parse_args()
 home=here.parent
 search=[here,home/'axis',home/'radial',home/'duality',home.parent/'qa',
         home/'a9-h3-closure'/'src',home/'a9-h4r1-core'/'src',home/'a9-h4r2-core'/'src']
 with tempfile.TemporaryDirectory(prefix='delacorte-') as temp:
    work=Path(temp)
    env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_PATH=str(work)+os.pathsep+os.environ.get('LEAN_PATH',''))
    done=set()
    def source(m):
        if m.startswith('OMA'):
            pref='OMAStatements.S_oeis_a261177' if m.startswith('OMAStatements.') else 'OMAReductions.R_oeis_a261177'
            if not m.startswith(pref):raise ValueError('Unknown dependency '+m)
            name='oeis-a261177'+m[len(pref):].replace('_','.')+'.lean'
            folder='statements' if pref.startswith('OMAStatements.') else 'reductions'
            paths=[opt.repository/folder/name]
            if opt.extra:paths.extend((opt.extra/folder/name,opt.extra/name))
            src=next((f for f in paths if f.is_file()),None)
            if not src:raise FileNotFoundError(f'Provide {folder}/{name}')
            dst=work/(m.replace('.','/')+'.lean')
            dst.parent.mkdir(exist_ok=True,parents=True)
            shutil.copyfile(src,dst)
            return work,dst
        for d in search:
            file=d/(m+'.lean')
            if file.is_file():return d,file
        raise FileNotFoundError(m)
    def build(m):
        if m in done or m.startswith(('Mathlib','Init','Lean','Std')):return
        if not re.fullmatch(r'[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*',m):raise ValueError(m)
        base,file=source(m)
        for dep in re.findall(r'^import (\S+)',file.read_text(),re.M):build(dep)
        output=work/(m.replace('.','/')+'.olean')
        flags=['-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false']
        if base==here:flags+=['-DwarningAsError=true']
        print('Checking',m,flush=True)
        subprocess.run(['lean',*flags,'-R',str(base),'-o',str(output),str(file)],env=env,check=True)
        if opt.kernel_all or base==here:
            subprocess.run(['leanchecker','--verbose',m],env=env,check=True)
        done.add(m)
    for m in opt.target:build(m)
if __name__=='__main__':main()
