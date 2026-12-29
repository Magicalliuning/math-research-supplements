"""Run from this checkout with Lean and the Mathlib dependencies available."""
import os
from pathlib import Path
import re
import subprocess
import tempfile

here = Path(__file__).resolve().parent
prior = here.parents[1] / "partial-results-20261228" / "shadows"
sources = {}


def add(name):
    if name in sources:
        return
    path = here / (name + ".lean")
    if not path.exists():
        path = prior / path.name
    for dep in re.findall(r"^import (\w+)", path.read_text(), re.M):
        if dep != "Mathlib":
            add(dep)
    sources[name] = path


for filename in sorted(here.glob("*.lean")):
    add(filename.stem)
with tempfile.TemporaryDirectory() as folder:
    env = dict(os.environ, LEAN_PATH=folder + os.pathsep + os.environ["LEAN_PATH"])
    for name, path in sources.items():
        print(name, flush=True)
        src = Path(folder) / path.name
        src.write_bytes(path.read_bytes())
        subprocess.run(["lean", "-j1", "-o", name + ".olean", src.name],
                       cwd=folder, env=env, check=True)
