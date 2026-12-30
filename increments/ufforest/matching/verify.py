"""Rebuild with Lean 4.33.1 and a matching Mathlib on LEAN_PATH.
Supply a checkout of lefttosolve2/open-math-agents at the revision in README.md.
No placeholder root theorem is loaded.
"""
from pathlib import Path
import hashlib
import os
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
sources = {}
problem = 'opg-negative-association-in-uniform-forests'
suffixes = ['', 'R1', 'R1.H2.R1', 'R1.H2.R1.H1.R1', 'R1.H2.R1.H1.R1.H2.R1',
            'R1.H2.R1.H1.R1.H2.R1.H2.R1', 'R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1']
if len(sys.argv) > 1:
    base = Path(sys.argv[1])
    for index, suffix in enumerate(suffixes):
        stem = problem + ('.' + suffix if suffix else '')
        path = ('reductions/' if suffix else 'statements/') + stem + '.lean'
        text = (base / path).read_text()
        if not index:
            root = text.split('theorem main : ')[1].split(' := by')[0]
            text = text.split('/-- **Pemantle')[0]+text[text.index('end OMA.S_'):]
        if index == 1:
            text = text.replace('type_of% @OMA.S_'+problem.replace('-','_')+'.main','('+root+')')
        key = 'OMA' + ('Reductions/R_' if suffix else 'Statements/S_') + stem.replace('-','_').replace('.','_')
        sources[key] = text
    if '--entry' not in sys.argv:
        sources['OldIncident'] = (base / ('proofs/' + problem + '.' + suffixes[4] + '.H1.lean')).read_text()
if '--entry' in sys.argv:
    requested = ['Entry']
else:
    requested = ['ProjectedMatching', 'Certify']
    if len(sys.argv) > 1:
        requested.extend(['MainLink','FullAudit'])
        if '--equivalence' in sys.argv or '--real' in sys.argv:
            requested.extend(['WordBase','WordRealize','Converse','FurtherAudit'])
if '--real' in sys.argv:
    requested.extend(['Subdivision','UniformLabels','RealWeights','WeightAudit',
                      'Entry','Ray','Triangle','IntervalTest','QuarticTest',
                      'PairGrid','MarkGrid','PairAudit','JoinGrid','RealGrid','JoinAudit'])
for name in requested:
    if name == 'WordBase':
        from assemble import word_source
        sources[name] = word_source(Path(os.environ.get('FOREST_WORDS', here.parent)))
    else:
        sources[name] = (here / (name+'.lean')).read_text()
for name,text in sources.items():
    if any(k in text for k in ('sorry','admit','native_decide','axiom ')):
        raise ValueError(name)
    if '--compare' in sys.argv:
        assert (here/(name+'.lean')).read_text() == text,name
    print(hashlib.sha256(text.encode()).hexdigest(),name,flush=True)
if '--compare' in sys.argv:
    sys.exit()
with tempfile.TemporaryDirectory() as tmp:
    paths = [tmp]+[str(Path(p).resolve()) for p in os.environ['LEAN_PATH'].split(os.pathsep) if p]
    env = dict(os.environ,LEAN_NUM_THREADS='1',LEAN_PATH=os.pathsep.join(paths))
    for name,text in sources.items():
        f=Path(tmp)/(name+'.lean')
        f.parent.mkdir(exist_ok=True,parents=True)
        f.write_text(text)
        options = ['-DautoImplicit=false','-DrelaxedAutoImplicit=false'] if name == 'Entry' else []
        subprocess.run(['lean','-j1',*options,'-R','.', '-o',name+'.olean',name+'.lean'],cwd=tmp,env=env,check=True)
    if '--entry' in sys.argv:
        report = (here/'EntryAxioms.lean').read_text()
        (Path(tmp)/'AuditEntry.lean').write_text(report)
        subprocess.run(['lean','-j1','AuditEntry.lean'],cwd=tmp,env=env,check=True)
