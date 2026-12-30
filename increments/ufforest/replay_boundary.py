"""Rebuild using Lean 4.33.1 and Mathlib on the search path."""
from pathlib import Path
import os, sys, subprocess, tempfile, hashlib
here = Path(__file__).resolve().parent
sources = {}
for name in ('RootRec', 'RootGraph', 'RootCut', 'WordEval', 'WordGraph', 'WordCompose', 'WordSemantics', 'WordMachine', 'WordTrace', 'FourFrame', 'FourClose', 'FourMatrix', 'FourGlue', 'FourSlack', 'FourAction', 'DetectDefs', 'Context', 'DetectProof', 'Recover', 'Match', 'Grid', 'Nineteen', 'PathLink', 'Bundles', 'Wires', 'WireTests', 'Raw', 'FourKernel', 'Center', 'TwoRoutes', 'BoundaryAudit'):
    sources[name] = (here / (name + ".lean")).read_text()
if "--compare" in sys.argv:
    for name, s in sources.items():
        assert (Path(name + ".lean")).read_bytes() == s.encode(), name
    print("Matched all local sources")
    sys.exit(0)
with tempfile.TemporaryDirectory() as directory:
    work = Path(directory)
    lp = [str(work)] + [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(lp), LEAN_NUM_THREADS="1")
    for name, s in sources.items():
        f = work / (name + ".lean")
        f.parent.mkdir(exist_ok=True)
        f.write_text(s)
        print(hashlib.sha256(f.read_bytes()).hexdigest(), name, flush=True)
        subprocess.run(["lean", "-j1", "-R", ".", "-o", name + ".olean", name + ".lean"],
                       check=True, env=env, cwd=work)
