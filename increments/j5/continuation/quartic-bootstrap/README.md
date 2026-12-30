# Iterating two fourth-moment bounds

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the derivation, formalization and verification. The inputs are motivated by the 171 and 711 end arcs of [Li and Wang](https://zenodo.org/records/25471971) and the joint fourth-moment estimate of [a22886, Section 3](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex).

[QuarticBootstrap.lean](QuarticBootstrap.lean) is a scalar argument for high-purity witnesses. Set

    R = 121/100
    F₄(m) = m⁴ + (R−m)² (1−m²)
    H(z,P) = 10P²/9 + (9/8)(z²−P/9)² − 2(1−P)².

If a finite real vector has squared norm at most one, all its entries are at least −1/2, and each entry other than a selected largest entry m is bounded in absolute value by R−m, its fourth moment is at most F₄(r) for max(m,0.847) ≤ r ≤ 1.

For 0.999 ≤ P ≤ 1, take F ≥ 10P²/9 − 2(1−P)². Suppose F ≤ 2F₄(r) whenever 0.847 ≤ r ≤ 1 and L ≤ r. This forces L > 0.847. If also H(z,P) ≤ F and z ≤ M for 1/2 ≤ z ≤ L−0.072, then L > 0.92 and M > 0.847. The evaluations use z = 0.775, 0.828 and 0.848.

The intended F is the sum of the two fourth moments of a witness and its partial transpose. In that application the lower bounds involving z need a product vector with a sufficiently large expectation. This file proves the scalar implications only. The operator hypotheses and remaining comparison are separate steps.

In a full checkout with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) plus dependencies on LEAN_PATH run `bash replay.sh`. See [verification.txt](verification.txt).
