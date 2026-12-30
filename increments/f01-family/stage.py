"""Build from a pristine, pinned OMA snapshot without distributing upstream files."""
import hashlib, os, subprocess, sys, urllib.request
from pathlib import Path

REV = "0d2955d45654338d55ed818b9d2c979483f2bd89"
ROOT = Path(__file__).resolve().parent
BASE = f"https://raw.githubusercontent.com/lefttosolve2/open-math-agents/{REV}/"
INPUTS = {
    "statements/oeis-a284024.lean": "868cd8ce8aeb086b9cbed9c6e1731d04eac5e406fb0ca5c333af125793219b6c",
    "statements/oeis-a284025.lean": "e2491a0a1057d11f693dbf5f61dd068e145dceaa5dc3088b5f414b210929b175",
    "statements/oeis-a284026.lean": "8db8c492a08ee06c23f0b4ded5c5dea0f5ffa5835920040c69158bfdaa4b8ecc",
    "statements/oeis-a284027.lean": "7b28ac2430a8ced296f3c548c2bf5031fb1c6406fa866805d240d624dab4dae6",
    "reductions/oeis-a284024.R1.lean": "54985334b0108a40d4fb04c72044e3d9a71d64503acdec04cf9effd0126beee4",
    "reductions/oeis-a284024.R2.lean": "4af5d361ef88b5748b2739a0aeb586a6fcc59b18944bd73373a07d413bfcc4e3",
    "reductions/oeis-a284025.R2.lean": "a4c3585fa5c0c342d7ffd191d62604a6b8ed18c5dc85f11b1da721376f8a388b",
    "reductions/oeis-a284026.R1.lean": "13c08dc20d614e696e3ded9c9b066db17cfad0d1cdfcdad5b44551d1e40f68b7",
    "reductions/oeis-a284027.R1.lean": "4c0283208dbd65a3c5d67eb8aa25d578949a70c807f5063f152be554651b8ebc",
    "proofs/oeis-a284024.R2.H1.lean": "8ebd73f519e784c8e8c18fc23a094cf7b2cdfc5271985670dfd62489a78ace6a",
    "proofs/oeis-a284024.R2.H2.lean": "fd53239b05f1c44280bb1ef81a37ca941af6f3e390592f6c8a0748530f134fc2",
}

def stage(dst, local=None):
    modules = []
    for src, expected in INPUTS.items():
        raw = (local/src).read_bytes() if local else urllib.request.urlopen(BASE + src, timeout=60).read()
        if hashlib.sha256(raw).hexdigest() != expected:
            raise ValueError(src)
        folder, name = src.split("/")
        if folder == "proofs":
            i = name[-6]
            mod = f"Firing{i}"
            tag = b"theorem OMA.solution :"
            if raw.count(tag) != 1:
                raise ValueError(src)
            raw = raw.replace(tag, f"theorem OMA.f01_H{i} :".encode())
        else:
            prefix = "OMAStatements/S_" if folder == "statements" else "OMAReductions/R_"
            mod = prefix + name[:-5].replace("-","_").replace(".","_")
        file = dst / (mod+".lean")
        file.parent.mkdir(exist_ok=True)
        file.write_bytes(raw)
        modules.append(mod)
    for mod in ["Unique", "Algebra", "Axis", "Family", "Seam"]:
        src = mod+".lean"
        (dst/src).write_bytes((ROOT/src).read_bytes())
        modules.append(mod)
    return modules

if __name__ == "__main__":
    out = Path(sys.argv[1]).resolve()
    out.mkdir()
    mods = stage(out, Path(sys.argv[2]) if len(sys.argv)>2 else None)
    env = os.environ.copy()
    env["LEAN_PATH"] = str(out)+os.pathsep+env.get("LEAN_PATH","")
    for m in mods:
        print("Checking", m, flush=True)
        result = subprocess.run(["lean","-j2","-o",m+".olean",m+".lean"],
                                cwd=out,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        print(result.stdout, flush=True)
        result.check_returncode()
        if "sorryAx" in result.stdout or "Lean.ofReduceBool" in result.stdout:
            raise RuntimeError(m)
