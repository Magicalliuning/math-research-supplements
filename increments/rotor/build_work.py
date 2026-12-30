"""Build one standalone Lean source over Mathlib, with no network access."""
from hashlib import sha256
from pathlib import Path
home = Path(__file__).resolve().parent
imports = {}
body = []
parts = "Dual Weight Curl Accounting Stream Variation Readout Trajectory Net Single Price Projection Absolute"
for name in parts.split():
    raw = (home / (name + ".lean")).read_text(encoding="utf-8")
    for line in raw.splitlines():
        if line.startswith("import "):
            if line.startswith("import Mathlib"):
                imports[line] = None
        else:
            body.append(line.rstrip())
body = ["noncomputable section", *body, "end"]
content = "\n".join([*imports, "", *body]) + "\n"
dest = Path("WorkCheck.lean")
if dest.exists() and dest.read_text(encoding="utf-8") != content:
    raise FileExistsError("Use a fresh directory or move the previous WorkCheck.lean first")
dest.write_text(content, encoding="utf-8")
print(sha256(content.encode()).hexdigest(), dest.name)
