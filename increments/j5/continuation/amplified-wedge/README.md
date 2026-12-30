# A joint threshold for the eight prefix comparisons

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the derivation, Lean proof and verification. Compare WEDGE in part E4 of [Yi Yu, 2026](https://zenodo.org/records/25777180) and the spectral comparisons in [a22886](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex). This package does not rely on their numerical certificates and makes no priority claim.

Take any trace-one real list w, with M=w₉ and P=Σ wᵢ². Suppose

    0 ≤ c ≤ 1/96,        (32c)² M ≤ 81(1−M),
    P ≤ M + (1−M)²/8 + c M(1−M).

[AmplifiedWedge.lean](AmplifiedWedge.lean) proves nonnegative pairing against **all** decreasing nonnegative spectra satisfying the one Hildebrand pencil `H x 6 5`. There is no ordering assumption on w. In particular one may take c=1/96 when M≤729/730. An ordered block-positive witness which separates some APPT spectrum would have to violate the purity inequality for every allowed c.

The estimate extends the [centered comparison](../centered-wedge). [SpreadRatio.lean](SpreadRatio.lean) uses the [cubic remainder](../cubic-spread) to gain a factor 1+c in the dispersion bound when 32cm ≤ 9(x₁−x₈), with m the mean of the first eight entries. In the other range the quantity C=V M(1−M), where V is the first eight entries’ sum of squared deviations, obeys C≤4AB and C≤2A² for A=m(1−M), B=x₉M. Completing a square gives (9/8)C≤(A+B)². Both ranges preserve the same price vector. This proof excludes a region of potential separators and leaves the remaining region open.

In a full checkout run `bash replay.sh` here with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with dependencies on LEAN_PATH. See [verification.txt](verification.txt).
