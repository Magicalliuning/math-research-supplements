# Rank 3 projection vertices, second part

Liuning Peng (Magicalliuning), 30 December 2026. The mathematical projection certificates and multipliers come from [a22886, Section 4](https://github.com/a22886/low-dim-ASEP-APPT/tree/8bce4aa18923421a66d54f15960fe44b25f22a13). The certificate layout is based on the earlier AGY-assisted Lean project. OpenAI Codex prepared the renderer, literal elaborator, aggregate proof and verification. No priority claim is made for the underlying tables.

[VertexPage31.lean](VertexPage31.lean) covers the other 16 sites after the [first 17](../vertices-3a/README.md). Each site uses one vector of 74 integer multipliers and five exact contractions. The 96 underlying checks are by kernel reduction. The aggregate theorem is `Qutrit.VertexPage31.all_vertices`. This step does not check positive semidefiniteness on squares.

[CertificateLiterals.lean](CertificateLiterals.lean) converts length-prefixed literals to ordinary Lean lists, tuples, natural numbers and signed constructors. It never constructs a proof. The equations are still checked by the kernel and replayed using leanchecker. [LiteralExamples.lean](LiteralExamples.lean) checks that all five encodings reduce to the ordinary constructors.

## Replay

Use Lean 4.33.1, leanchecker, Python 3 and a full checkout. Supply the unmodified [checks/multipliers.py](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/checks/multipliers.py) file at commit `8bce4aa18923421a66d54f15960fe44b25f22a13`. It is distributed separately.

    bash replay.sh /path/to/multipliers.py

The renderer checks the data digest, reads the integer records without executing the file and reconstructs the Lean declarations. The virtual prefix `@packed/` in [sources.sha256](sources.sha256) marks a local reconstruction followed by [literal encoding](pack_literals.py). The script verifies the resulting Lean source hash before compilation. Add `--sources-only` to verify file and regeneration hashes alone. [Verification output](verification.txt) records author checks.
