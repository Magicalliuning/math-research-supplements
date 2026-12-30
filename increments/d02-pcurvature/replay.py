"""Serial, fresh Lean check. Run inside the pinned Mathlib environment.

Use --gln PATH for the additional statement compatibility check. Only
the original Curvature and Statement sources are needed for that check.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
UPSTREAM = {
    "PCurvature/Statement/Curvature.lean": "6e0a4e1162145908b70c737c16521f2e6509a748",
    "PCurvature/Statement.lean": "da9700d5087e71ae8b217e82f33b23d107a3673a",
}

def run():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--gln", type=Path)
    ap.add_argument("--lean", default="lean")
    args = ap.parse_args()
    version = subprocess.check_output([args.lean, "--version"], text=True).strip()
    print(version, flush=True)
    if not version.startswith("Lean (version 4.34.1,"):
        raise RuntimeError("D02 pins Lean 4.34.1")
    path = [str(Path(x).resolve()) for x in os.environ["LEAN_PATH"].split(os.pathsep)
            if x and not (Path(x) / "PCurvatureLinearODE").exists()
            and not (Path(x) / "PCurvature").exists()]
    files = {str(p.relative_to(ROOT)):p.read_bytes()
             for p in sorted((ROOT/"PCurvatureLinearODE").glob("*.lean"))}
    if args.gln:
        for name,digest in UPSTREAM.items():
            data = (args.gln/name).read_bytes()
            if hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()!=digest:
                raise RuntimeError("Unexpected upstream source " + name)
            files[name]=data
        name = "compatibility/Upstream.lean"
        files[name]=(ROOT/name).read_bytes()
    with tempfile.TemporaryDirectory(prefix="d02-lean-") as td:
        src = Path(td)
        out = src/"out"
        out.mkdir()
        shutil.copyfile(ROOT/"lean-toolchain",src/"lean-toolchain")
        env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join([str(out)]+path))
        done=set()
        active=set()
        audit=[]
        def verify(name):
            if name in done:
                return
            if name in active:
                raise ValueError("Cyclic import "+name)
            active.add(name)
            data=files[name]
            text=data.decode()
            for dep in re.findall(r"^import\s+([\w.]+)",text,re.M):
                if dep.startswith(("PCurvature.", "PCurvatureLinearODE.")):
                    verify(dep.replace(".","/")+".lean")
            (src/name).parent.mkdir(parents=True,exist_ok=True)
            (src/name).write_bytes(data)
            ole=(out/name).with_suffix(".olean")
            ole.parent.mkdir(parents=True,exist_ok=True)
            print("CHECK",name,hashlib.sha256(data).hexdigest(),flush=True)
            proc=subprocess.run([args.lean,"-j1","-M9000","-DautoImplicit=false",
                "-DrelaxedAutoImplicit=false","-o",str(ole),name],cwd=src,env=env,
                text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            log=proc.stdout
            print(log,end="",flush=True)
            if proc.returncode or not ole.exists() or re.search(
                    r"sorryAx|declaration uses .?sorry|ofReduceBool|trustCompiler",log):
                raise RuntimeError("Failed Lean check "+name)
            reports=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",log)
            requested=re.findall(r"^#print axioms (\S+)",text,re.M)
            if [n for n,_ in reports]!=requested:
                raise RuntimeError("Axiom report mismatch "+name)
            for n,raw in reports:
                if not {s.strip() for s in raw.split(",")} <= ALLOWED:
                    raise RuntimeError("Unexpected axiom at "+n)
                audit.append(n)
            done.add(name)
            active.remove(name)
        for filename in files:
            verify(filename)
        targets=[n for n in audit if n.startswith("D02Audit.PCurvatureLinearODE.")]
        if len(set(targets))!=17:
            raise RuntimeError("Incomplete challenge audit")
        print("PASS",len(done),"modules,",len(set(audit)),
              "distinct axiom reports,",len(targets),"challenge statements",flush=True)

if __name__=="__main__":
    run()
