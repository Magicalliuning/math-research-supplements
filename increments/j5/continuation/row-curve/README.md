# The high-negative-root range for the weighted row model

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the mathematics, Lean proof and checks. This applies the two-row comparison of [Pei Li and Bang-Hai Wang](https://zenodo.org/records/25471971), analytic note `c5aad4aa`, to our [scalar direction test](../end-curve/README.md).

[RowCurve.lean](RowCurve.lean) proves the following for every instance of the [weighted scalar estimates](../row-selection/README.md). If 12/25 ≤ m ≤ 1/2, the price is at most one on the **whole** parameter interval,

    (1−k²) H + (k²+2k−1) m ≤ 1    for √2−1 ≤ k ≤ 1.

First evaluate the price at 3/4, obtaining 7H+17m ≤ 16. If d = H−m exceeds 1/2 and m² > d(1−d), the maximizing slope m/d must be less than 3/4 by the row inequality. Together these bounds contradict m ≥ 12/25. The two-coordinate equivalence then covers all k.

With the additional separate upper bounds m ≤ 1/2 and H ≤ (1+√2)/2, `residual` narrows any failed two-coordinate test in the model to

    √2/4 < m < 12/25,     d > 1/2,     m² > d(1−d),     √2−1 < m/d < 3/4.

The hypotheses include the common row data. The present result alone does not prove their existence for every block-positive witness and does not close the 162 spectral family.

Run `bash replay.sh` here in a full checkout with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and its dependencies on LEAN_PATH. See [verification.txt](verification.txt).
