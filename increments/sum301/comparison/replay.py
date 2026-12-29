"""Replay the cross-sequence proof with the pinned public erase303 companion.
Run from a Mathlib 4.33.1 environment, supplying the erase303 directory after
running its own prepare.py. No network access is needed by this script.
"""
import hashlib
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

expected = {
    "Prior": "f0bbe9ddde7c54df908d2d812a2376cdbc1fb0e37898bfed2b8345c7d85a8311",
    "Lift": "00962f4ac512de622e3e5ffb14e622130b4dd713217e2c53b58d38b29a6215d2",
    "Suffix": "8f77d00cbfb8fffc3f33b2c3d4d0059d04db67e16552fde6d34a7aad0827514b",
    "Growth": "081f82363e298de0cb3e5a288721fa25d7192d4a97c9582260e2682c768cd6b2",
    "Rows": "780b2d65ce1a7068fd64d95066cbce8094113b223063d87d6c2d93be3ce57c0f",
    "Marker": "3ccc980f4ed4306a7943bcb6333d61da306e0953418ae38a24cd0293222211d1",
    "Near": "f43df0aadf510e6ab81abd128459e56033c99c8fb9da859bf09cf272169bc3db",
    "Trim": "6f6924938a97dbac964195d57d8706a9aacf150e09d3838db84f81c24ca84307",
    "Least": "885d8f0df4d672b936a4bd0e95c72ea9342126074cd33311a9b7663f1bfe2a64",
    "Stable": "38f99cb8a76bdebec2736eba05a3ce65df62a1d8ed8d2f6a65009839a7977b13",
    "Powers": "2f826332b26c21045dca9e1c21acd8c80d7d1242b301971386aefb1f293f7a76",
    "Budget": "0941beed21d706a54b11d13ee65ae9f84bf3d6ef7f0301132dab61f47c4e71ee",
}

def build():
    erase = Path(sys.argv[1]).resolve()
    here = Path(__file__).resolve().parent
    own = here.parent
    local = [
        "OMAStatements/S_oeis_a301743", "OMAReductions/R_oeis_a301743_R1",
        "OMAReductions/R_oeis_a301743_R1_H2_R1", "Absorb", "PrefixGrowth",
        "Crossings", "Inventory", "Opportunities", "Window", "BeforeChoice", "Ordered"
    ]
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        out = root / "out"
        env = dict(os.environ, LEAN_PATH=str(out) + os.pathsep + os.environ.get("LEAN_PATH", ""))
        for module in [*expected, *local, "CommonWindow"]:
            src = erase if module in expected else (here if module == "CommonWindow" else own)
            name = module + ".lean"
            incoming = src / name
            if module in expected and hashlib.sha256(incoming.read_bytes()).hexdigest() != expected[module]:
                raise ValueError("Unexpected dependency version for " + name)
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            (out / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(incoming, root / name)
            subprocess.run(["lean", "-j1", "-R", str(root), "-o",
                            str(out / (module + ".olean")), name], cwd=root, env=env, check=True)

if __name__ == "__main__":
    build()
