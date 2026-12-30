# Selecting the slope for a possible 162 violation

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the mathematics, Lean and verification. Compare [Pei Li and Bang-Hai Wang's supplementary arguments](https://zenodo.org/records/25471971) on the 162 family, especially `c5aad4aa` and `ab329958`. The two-row argument and the underlying spectral comparison are due to Li and Wang.

[RowSelection.lean](RowSelection.lean) combines the [row window](../row-window/README.md) with a scalar decomposition model. For an arbitrary finite family, pᵢ ≥ 0, xᵢ²+yᵢ² = 1, g ≥ 0, w in [0,1] and g+Σpᵢ = 1−w, the inputs are 0 ≤ b ≤ a ≤ 1 and

    z² ≤ w(1−w)(a+b−a²−b²)
    H ≤ g + Σpᵢ((1−b)xᵢ² + (1−a)xᵢ yᵢ) + aw + 2z
    m ≤ Σpᵢ xᵢ yᵢ + w(1−2m)/m.

The second and third conditions concern two different directions, with the same weights. Write A(t) = 1−t², B(t) = t²+2t−1. If 3/4 ≤ t ≤ 1 and m ≥ t/(1+t²), then A(t)H+B(t)m ≤ 1.

Now set d = H−m. Suppose 0 < m ≤ 1/2, d > 1/2 and m² > d(1−d). The unique maximizing parameter of the price is t = m/d by completing the square. It satisfies 0 < t < 1, m > t/(1+t²) and the price exceeds one. Consequently t < 3/4 under the three displayed estimates. The scalar selection step does not require optimizing over all matrices. It does not prove that the estimates hold for every block-positive witness.

Run `bash replay.sh` here in a full checkout with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and its dependencies on LEAN_PATH. The [verification output](verification.txt) records author checks.
