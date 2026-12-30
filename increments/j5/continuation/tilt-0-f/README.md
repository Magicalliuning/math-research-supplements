# Two further closed boxes for the row-zero comparison

Liuning Peng (Magicalliuning), 30 December 2026. The mathematical comparison and parameters come from [a22886, Section 6](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex). These integer witnesses came from our AGY-assisted calculation. OpenAI Codex assisted with the review, compact data representation, kernel proofs and documentation. No priority claim.

[TiltCert0Leaf05.lean](TiltCert0Leaf05.lean) contains 700 leaves in two subtrees of the row from [the first four subtrees](../tilt-0-a). These Lean equalities use kernel decision and independent replay. No native decision procedure is needed.

| Theorem in Qutrit.TiltCert0 | w | z | ε |
| --- | --- | --- | --- |
| hok_44 | [.75,1] | [.75,1] | [0,.1875] |
| hok_47 | [.5,1] | [.5,1] | [.1875,.375] |

The table divides the exact integer endpoints by 10¹². These are local [checker](../../../2026-12-30/two-qutrits/TiltChecker.lean) results only. The remaining subtrees, [real soundness](../../../2026-12-30/two-qutrits/TiltSoundness.lean) and the matrix comparison have separate obligations.

In a full checkout run `bash replay.sh` here with Lean 4.33.1 and leanchecker. No Mathlib import is required for the arithmetic. See [verification.txt](verification.txt).
