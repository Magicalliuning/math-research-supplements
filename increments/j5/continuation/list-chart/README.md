# Three bounded directions for a joint two-triple certificate

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the mathematics and Lean proofs. This continues the [balanced-pair construction](../list-balance/README.md) for the [Hildebrand tests](https://arxiv.org/abs/quant-ph/0502170). See also [Li and Wang](https://zenodo.org/records/25472047) for the reduction using two active kernels and [a22886](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex) for the supporting lists. No priority claim is made.

[ListChart.lean](ListChart.lean) factors every compatible pair p,q of total squared length one as

    p = p₀ (1,v,w)
    q = q₀ (1,r,2vr−w).

The direction parameters obey 0 ≤ w ≤ v ≤ 1, w ≤ v² and r² ≤ 2vr−w ≤ r ≤ 1. In particular both triples are decreasing and the mixed middle-order expression vanishes. The two scaling factors still have to be selected simultaneously.

This parametrization includes a vanishing column. If p = 0 and the other direction is (1,r,s), take v = s/r, w = s. If q = 0, take r = w/v. In the degenerate case of a zero divisor the numerator vanishes, and the proof uses zero for the quotient. See `Qutrit.CommonList.factor_chart` and the two reciprocal direction lemmas.

The result concerns a choice of directions for feasible lists. It makes no universal assertion about spectra of block-positive operators. Run `bash replay.sh` here in a full checkout with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and its dependencies on LEAN_PATH. See [verification.txt](verification.txt) for the author checks.
