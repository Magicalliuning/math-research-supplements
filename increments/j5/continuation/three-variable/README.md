# An exact three-variable test for any set of spectral gaps

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the proof and verification. The mathematical setting is [Hildebrand's criterion](https://arxiv.org/abs/quant-ph/0502170) and [Johnston and Patterson's Theorem 5](https://arxiv.org/pdf/1708.05901#page=20). For the application compare [a22886, Section 4](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex). No priority claim is made.

[ListEliminate.lean](ListEliminate.lean) proves `Qutrit.CommonList.three_variable`. Fix any eight real numbers b and any subset S of the eight gaps. Then b is admissible on S, in the sense of [the exact list dual](../list-dual/README.md), precisely when three reals v,w,r pass the following tests.

1. Require 0 ≤ w ≤ v ≤ 1, w ≤ v² and r² ≤ 2vr−w ≤ r ≤ 1.
2. Take p = (1,v,w) and q = (1,r,2vr−w). For each i in S use the two Hildebrand pencils H₁,H₂ and the spectrum Eᵢ with i initial ones to form

       fᵢ = −pᵀ H₁(Eᵢ) p / 2 − bᵢ ‖p‖²
       gᵢ = −qᵀ H₂(Eᵢ) q / 2 − bᵢ ‖q‖².

3. Require fᵢ ≥ 0 or gᵢ ≥ 0 at every selected position. For every i,j in S with fᵢ < 0 and gⱼ < 0 require fᵢgⱼ ≤ gᵢfⱼ.

There is no mixture variable in this test. The proof combines the [compatible directions](../list-chart/README.md) and the [common-weight equivalence](../two-weights/README.md). It recovers a single pair of triples which works at every selected position. All three real parameters lie in the unit interval. The theorem `fail_three` returns an ordered spectrum with both pencils positive semidefinite and a strictly excessive bill if the test fails. A counterexample to absolute separability would additionally require a list arising from a genuine block-positive operator.

Run `bash replay.sh` here in a full checkout using Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with its dependencies on LEAN_PATH. See [verification.txt](verification.txt) for author checks.
