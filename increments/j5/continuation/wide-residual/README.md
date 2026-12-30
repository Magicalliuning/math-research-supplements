# A uniform residual inequality without a subdivision table

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the derivation, Lean formalization and verification. The underlying block estimates and variables come from [a22886, Section 5](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex). This is a coarser scalar estimate across a wider interval, intended for a test of realizability near purity one. No priority claim is made.

[WideResidual.lean](WideResidual.lean) proves `Qutrit.WideResidual.wide`. For 1/4 ≤ g and g² ≤ 2 put t = T−b+g²s+2gu. Assume b,u,h ≥ 0, 2u ≤ b, s ≤ T−b and

    2gh ≤ t
    j ≤ b(t+2gh)
    S ≤ t²−2gu(1+g²)s−g²(2+g²)s²
    K ≤ b²+2(h²−u²)+2j+S.

Then K+b² ≤ 12T². No normalization T=1 or a priori sign on s is needed. The calculation puts r = T−b/2, bounds t by (1+g²)r, and obtains 2h²+t² ≤ 12r² from (1+2x)(1+x)² ≤ 24x for 1/16 ≤ x ≤ 2. A completed square gives S ≤ t²+5u². The bound uses only these real inequalities.

The theorem is a scalar implication. Applying it to a particular conditional Hermitian matrix requires the block inequalities in the same basis. It does not establish the sharper norm bounds needed elsewhere in the two-qutrit problem.

Run `bash replay.sh` with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with dependencies on LEAN_PATH. See [verification.txt](verification.txt) for author checks.
