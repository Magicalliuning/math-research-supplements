# Elimination of the common parameter at ranks 1 and 7

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the mathematics, Lean proofs and verification. The underlying three-level family is the 162 comparison in [Pei Li and Bang-Hai Wang's supplementary work](https://zenodo.org/records/25472047). See also [their analytic material](https://zenodo.org/records/25471971) on that family. The list formulation uses [a22886, Section 4](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex). This contribution makes no claim of priority for the spectral family.

[EndCurve.lean](EndCurve.lean) eliminates the scalar in the [common-interval test](../end-intervals/README.md) for the two positions 1 and 7. Let m = b₁ and H = 1+b₇ for a proposed real list, and put d = H−m. Then the following are necessary and sufficient.

* m ≤ 1/2.
* H ≤ (1+√2)/2.
* If m > √2/4 and d > 1/2, then m² ≤ d(1−d).

The equivalences are `Qutrit.CommonList.fits17_iff` and `valid17`. In the third case the reverse construction uses t = m/d. The two other choices are t = √2−1 and t = 1. The forward argument tests the curve of prices

    m(2k+k²−1) + H(1−k²) ≤ 1     for √2−1 ≤ k ≤ 1.

The proof applies to any real list. The extra inequality for all actual block-positive witnesses has not been established by this computation. In particular this statement alone does not close the 162 family.

Run `bash replay.sh` here in a full checkout with Lean 4.33.1 and leanchecker in PATH, plus [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and dependencies on LEAN_PATH. [Verification output](verification.txt) records author checks.
