"""Rebuild using Lean 4.33.1 and Mathlib on the search path."""
from pathlib import Path
import os, sys, subprocess, tempfile, hashlib
here = Path(__file__).resolve().parent
repo = Path(sys.argv[1]).resolve()
problem = "opg-negative-association-in-uniform-forests"
stem = problem.replace("-", "_")
sources = {}
s = (repo / "statements" / (problem + ".lean")).read_text()
root = s.split("theorem main : ")[1].split(" := by")[0]
sources["OMAStatements/S_" + stem] = s[:s.index("/-- **Pemantle")] + s[s.index("end OMA.S_"):]
for suffix in ("R1", "R1.H2.R1", "R1.H2.R1.H1.R1", "R1.H2.R1.H1.R1.H2.R1"):
    t = (repo / "reductions" / (problem + "." + suffix + ".lean")).read_text()
    if suffix == "R1":
        t = t.replace("type_of% @OMA.S_" + stem + ".main", "(" + root + ")")
    sources["OMAReductions/R_" + stem + "_" + suffix.replace(".", "_")] = t
for name in ('Pressure', 'RootRec', 'RootGraph', 'RootCut', 'RootStep', 'RootPair', 'RootApply', 'WordEval', 'WordGraph', 'WordCompose', 'WordSemantics', 'WordMachine', 'WordTrace', 'FourFrame', 'FourClose', 'FourMatrix', 'FourGlue', 'FourSlack', 'FourAction', 'DetectDefs', 'Context', 'DetectProof', 'Recover', 'Match', 'Grid', 'Nineteen', 'PathLink', 'Bundles', 'Wires', 'WireTests', 'PinGoal', 'Translate', 'Attained', 'SimpleAudit'):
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
