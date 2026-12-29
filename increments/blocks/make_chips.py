"""Assemble the exact upstream two-permutation theorem without unrelated imports.
Pass the root of lefttosolve2/open-math-agents at revision
96f7ff5f5337f95c536b586f910b2c139a895a8e as the first argument.
"""
from pathlib import Path
from hashlib import sha256
import sys

root = Path(sys.argv[1])

def pinned(path, digest):
    data = (root / path).read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"expected the pinned source for {path}")
    return data.decode("utf-8")

base = pinned("reductions/finance-monotone-count-vector-blocks.R3.lean",
    "4dae58bb94513c9060f093af83f3b65aaf1ae4d66a657ee3444f5b975eaadd79")
proof = pinned("proofs/finance-monotone-count-vector-blocks.R3.H3.lean",
    "3c648348e77d090d27124109e78f71cb0237aacc4929733d868867ad0dcef3d6")
ns = "OMA.R_finance_monotone_count_vector_blocks_R3"
target = base[base.index("def H3 : Prop") : base.index("lemma deal")]
with Path("Chips.lean").open("x") as out:
    out.write("import Mathlib\n-- @dataventurex, OMA PRs 394521 and 395130. Isolated H3.\n")
    out.write("open Finset\nnamespace "+ns+"\n"+target+"end "+ns+"\n")
    out.write(proof[proof.index("/-!") :])
