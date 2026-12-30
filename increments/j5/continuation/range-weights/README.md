# A cubic inequality on the eight gap weights

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the proof and exact checks. The motivation is the dispersion bound on the eight largest eigenvalues in [a22886, Section 6](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex). No priority claim is made.

[RangeWeights.lean](RangeWeights.lean) treats nonnegative weights g₁,…,g₈ on initial segments of lengths 1 through 8. Put

    T = Σ i gᵢ
    C = Σ min(i,j) gᵢ gⱼ
    H = Σ (1{i≥4}+1{i≥6}) gᵢ
    R = (g₁+⋯+g₇)² + (g₂+⋯+g₆)².

Then H(8C−T²) ≤ 2TR. The proof checks all 8³ ordered index triples using exact natural numbers. It sums each coefficient with its two cyclic permutations, which leaves its contribution to the cubic unchanged up to the common factor three. The generic comparison lemma applies to any finite index set. The numerical coefficient test uses ordinary kernel reduction. No real comparison is evaluated by an external solver.

The connection to ordered entries and the Hildebrand spectral inequalities is a separate step. Use a full checkout with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and dependencies on LEAN_PATH. Run `bash replay.sh` here. See [verification.txt](verification.txt).
