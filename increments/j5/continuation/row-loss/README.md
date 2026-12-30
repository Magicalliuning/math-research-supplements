# Truncation estimate for the least Schmidt component

Liuning Peng (Magicalliuning), 30 December 2026. This is an independent Lean proof of the **scalar part** of Pei Li and Bang-Hai Wang's truncation inequality (2) for the 162 family. See [their proof materials](https://zenodo.org/records/25471971), analytic note `c5aad4aa`, and the [paper](https://zenodo.org/records/25472047). OpenAI Codex assisted with the proof and verification. The mathematical truncation argument is due to Li and Wang.

[RowLoss.lean](RowLoss.lean) works with a real tuple `Trial m`. Its first three entries are ordered nonnegative Schmidt amplitudes x ≥ y ≥ z of squared length one. The remaining entries p,q,d,e,r,s,u,v are nonnegative with sum one and u+v ≤ r+s. In the intended application they stand for the diagonals 00,11,22, the sum at 01 and 10, then 20,21,02,12. Put w = d+r+s. The two input inequalities are

    m ≤ xy e + xz(r+u) + yz(s+v)
    (m+d)z ≤ x(√(dp)+√(ru)) + y(√(dq)+√(sv)).

For m positive and 5m² ≥ 1 the proof gives 2z ≤ y and

    (m+d) z² / (1−z²) ≤ w (1−2m) / m.

In particular no division by a possibly zero Schmidt amplitude is used. The intermediate bounds on p+q+u+v and on (m+d)² z² are available separately. This file does not establish the two displayed inputs for a physical operator or settle the 162 comparison.

Use a full checkout, Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with its dependencies on LEAN_PATH. Run `bash replay.sh` here. The [verification output](verification.txt) records author checks.
