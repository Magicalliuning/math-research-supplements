# First four subtrees of the row-zero integer comparison

Liuning Peng (Magicalliuning), 30 December 2026. The mathematical comparison and its row parameters come from [a22886, Section 6](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex). Our AGY-assisted computation generated these integer witnesses. OpenAI Codex assisted with the review, lossless data representation, subdivision into modules, clean compilation, kernel replay and documentation. No priority claim.

[TiltCert0Leaf00.lean](TiltCert0Leaf00.lean) proves four exact Boolean `checkTree` equalities in the namespace `Qutrit.TiltCert0`. The four subtrees contain 1,418 leaves. The closed boxes, after dividing the integer endpoints by 10¹², are

| theorem | w | z | ε |
| --- | --- | --- | --- |
| hok_0 | [0,.5] | [0,.5] | [0,.1875] |
| hok_1 | [0,.5] | [0,.5] | [.1875,.375] |
| hok_3 | [0,.25] | [.5,1] | [0,.1875] |
| hok_4 | [.25,.5] | [.5,1] | [0,.1875] |

The row is defined in [TiltCert0Header](TiltCert0Header.lean). The [literal reader](TiltLiterals.lean) constructs data only, including the supplied square-root bounds. The kernel checks the [integer algorithm](../../../2026-12-30/two-qutrits/TiltChecker.lean) by definitional equality. No native decision procedure is used. Each of these four theorems has no axioms. This is partial arithmetic coverage. The other subtrees, their assembly, [real soundness](../../../2026-12-30/two-qutrits/TiltSoundness.lean) and the matrix application are separate.

In a full checkout run `bash replay.sh` here with Lean 4.33.1 and leanchecker. These checks use Lean's toolchain alone. See [verification.txt](verification.txt).
