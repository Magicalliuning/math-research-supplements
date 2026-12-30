"""Use lake env python3 recheck.py /path/to/open-math-agents in Lean 4.33.1 with Mathlib."""
import os, sys, subprocess as sp, re, tempfile, hashlib
from pathlib import Path
src=Path(__file__).resolve().parent
prior=src.parent/'parity-tests'
repo=Path(sys.argv[1]).resolve()
inputs=[
 ('statements/oeis-a286297.lean','OMAStatements/S_oeis_a286297','43ef4841658e774ba6947baf1fef1ea4bd305653'),
 ('reductions/oeis-a286297.R1.lean','OMAReductions/R_oeis_a286297_R1','4500eebee5399243292b35f44650c6ff0d6151de'),
 ('reductions/oeis-a286297.R1.H2.R2.lean','OMAReductions/R_oeis_a286297_R1_H2_R2','df3d7dcb37cc8a56941f14b72e8c539df44abe16'),
 ('proofs/oeis-a286297.R1.H1.lean','Injection','42184180979b3f0491c95f1b1c48811071db02ca')]
def validate(report):
    for name in re.findall(r'^#print axioms (\S+)$',(prior/'SignedGuard.lean').read_text()+'\n'+(src/'RowRate.lean').read_text(),re.M):
        tag="'"+name+"'"
        if tag+' does not depend on any axioms' in report: continue
        match=re.search(re.escape(tag)+r' depends on axioms: \[([^\]]+)\]',report)
        if not match or {a.strip() for a in match.group(1).split(',')}-{'propext','Classical.choice','Quot.sound'}:
            raise SystemExit('Check failed on '+name)
    print('Axiom audit passed.')
if __name__=='__main__':
    version=sp.check_output(['lean','--version'],text=True)
    if 'version 4.33.1,' not in version:raise SystemExit(version)
    search=[str(Path(i).resolve()) for i in os.getenv('LEAN_PATH','').split(os.pathsep) if i]
    with tempfile.TemporaryDirectory() as temp:
        root=Path(temp)
        os.environ['LEAN_PATH']=os.pathsep.join([temp]+search)
        mods=[]
        for path,mod,expected in inputs:
            data=(repo/path).read_bytes()
            if hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()!=expected:raise SystemExit('Unexpected source '+path)
            dst=root/(mod+'.lean')
            dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(data)
            mods.append(mod)
        for mod in ['Signed','SignedGuard','RowRate']:
            if mod=='RowRate':
                data=(src/(mod+'.lean')).read_bytes()
            else:
                data=(prior/(mod+'.lean')).read_bytes()
                digest={'Signed':'7465477a955db1b71d9a4c718d733b4d38743997d5ba9b6ac589e41501fac4e1',
                        'SignedGuard':'4c2396b63f4411035f9378f4ee6969766914403676a0cca45f7ae10c4223dafc'}
                if hashlib.sha256(data).hexdigest()!=digest[mod]:raise SystemExit('Unexpected source '+mod)
            if re.search(rb'\b(sorry|admit|axiom|native_decide|sorryAx|unsafe|set_option)\b',data):raise SystemExit(mod)
            (root/(mod+'.lean')).write_bytes(data)
            mods.append(mod)
        audit=''
        for mod in mods:
            opts=[] if mod not in ('Signed','SignedGuard','RowRate') else ['-DwarningAsError=true','-DautoImplicit=false','-DrelaxedAutoImplicit=false']
            print(mod,hashlib.sha256((root/(mod+'.lean')).read_bytes()).hexdigest(),flush=True)
            p=sp.run(['lean','-j1','-M8192',*opts,'-R',temp,'-o',mod+'.olean',mod+'.lean'],cwd=root,text=True,stdout=sp.PIPE,stderr=sp.STDOUT)
            print(p.stdout,flush=True);p.check_returncode()
            if mod in ('SignedGuard','RowRate'):audit+=p.stdout+'\n'
        validate(audit)
