"""Replay selected Lean sources in a fresh directory using an existing Mathlib environment."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
COMMON = "CoreInt CoreProd CoreMinor CoreCap".split()
LIBS = {"CoreRun": COMMON + ["CoreRun"],
        "CoreMesh": COMMON + "CoreBeams CoreField CorePrep CorePolar CoreMesh".split()}
EMIT = set(sum(LIBS.values(), []))
PLUGINS = {f"Check{kind}{n}": lib for kind, lib in (("Caps", "CoreRun"), ("Inner", "CoreMesh"))
           for n in (4, 5, 6)}

def native(build, tool, name):
    target = build / ("lib" + name + ".so")
    if not target.exists():
        for module in LIBS[name]:
            obj = build / (module + ".o")
            if not obj.exists():
                subprocess.run([tool / "bin/clang", "-fintegrated-cc1", "-O3", "-fPIC", "-isystem",
                    tool / "include/clang", "-I" + str(tool / "include"), "-c", module + ".c",
                    "-o", obj], cwd=build, check=True)
        subprocess.run([tool / "bin/ld.lld", "-shared", "--threads=1", "-o", target,
                       *[m + ".o" for m in LIBS[name]]], cwd=build, check=True)
    return target

def prepare(name, extensions):
    project = ROOT / name
    src = project / ("src" if name == "delacorte" else "lean")
    names = (project / "modules.txt").read_text().split()
    if extensions:
        if name != "two-qutrits":
            raise ValueError("--extensions applies only to two-qutrits")
        names += (project / "extensions.txt").read_text().split()
    seen = set()
    for m in names:
        if not re.fullmatch(r"[A-Za-z0-9_]+", m) or m in seen:
            raise ValueError(m)
        text = (src / (m + ".lean")).read_text()
        for dep in re.findall(r"^import +([\w.]+)", text, re.M):
            if dep.split(".")[0] not in {"Init","Std","Mathlib","Lean","Batteries","Qq","Aesop","OMAReductions"} and dep not in seen:
                raise ValueError(f"{m} imports {dep} out of order")
        for path in re.findall(r'include_str "([^"]+)"', text):
            if not (src / path).is_file():
                raise ValueError(path)
        seen.add(m)
    return src, names

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", choices=["delacorte", "half-connected", "ternary-squares", "two-qutrits"])
    parser.add_argument("--extensions", action="store_true")
    parser.add_argument("--check-order", action="store_true")
    parser.add_argument("--kernel", action="store_true", help="also run leanchecker on each module")
    args = parser.parse_args()
    src, names = prepare(args.project, args.extensions)
    print(args.project, len(names), "modules", flush=True)
    if args.check_order:
        return
    tool = Path(subprocess.check_output(["lean","--print-prefix"], text=True).strip())
    lean = tool / "bin/lean"
    version = subprocess.check_output([lean,"--version"], text=True)
    print(version.strip(), flush=True)
    if "version 4.33.1," not in version:
        raise ValueError("use Lean 4.33.1")
    paths = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH","").split(os.pathsep) if p]
    with tempfile.TemporaryDirectory(prefix="math-replay-") as tmp:
        build = Path(tmp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp, *paths]), LEAN_NUM_THREADS="1")
        if (src / "input").is_dir():
            shutil.copytree(src / "input", build / "input")
        def run(cmd):
            subprocess.run(cmd, cwd=build, env=env, check=True)
        for m in names:
            shutil.copyfile(src / (m + ".lean"), build / (m + ".lean"))
            cmd = [lean,"-j1","-DautoImplicit=false","-DwarningAsError=true"]
            if args.project == "two-qutrits":
                if m in EMIT:
                    cmd += ["-c", m + ".c"]
                if m in PLUGINS:
                    cmd.append("--plugin=" + str(native(build, tool, PLUGINS[m])))
            run(cmd + ["-o", m + ".olean", "./" + m + ".lean"])
            print("compiled",m,flush=True)
        if args.project == "delacorte":
            (build / "Probe.lean").write_text("import R1Main\n#check Delacorte.paired_symmetry\n#print axioms Delacorte.paired_symmetry\n")
            run([lean, "-j1", "Probe.lean"])
        if args.kernel:
            for m in names:
                run(["leanchecker", "--verbose", m])

if __name__ == "__main__":
    main()
