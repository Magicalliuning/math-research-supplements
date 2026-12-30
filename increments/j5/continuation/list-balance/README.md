# A simultaneous middle-order identity for admissible lists

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the mathematics, proof and verification. We use the [Hildebrand pencils](https://arxiv.org/abs/quant-ph/0502170), the spectral-duality framework of [Johnston and Patterson, Theorem 5](https://arxiv.org/pdf/1708.05901#page=20), and the admissible-list setting of [a22886, Section 4](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex). Compare the bilinear relation for two active kernels in [Rank.lean](../../Rank.lean) following [Li and Wang](https://zenodo.org/records/25472047). No priority claim is made.

For **any** subset S of the eight gaps and any real list b, [ListBalance.lean](ListBalance.lean) strengthens the [ordered two-triple characterization](../list-ordered/README.md). The same necessary and sufficient inequalities on S can always be witnessed by two nonnegative decreasing triples p,q of total squared length one satisfying all three extra conditions

    p₁² ≥ p₀ p₂
    q₁² ≤ q₀ q₂
    2 p₁ q₁ = p₀ q₂ + p₂ q₀.

Coordinates within each triple start at zero. No supporting spectrum or simultaneous kernel hypothesis is required. Either column may vanish. The theorem is `Qutrit.CommonList.balanced_dual`.

Start with any simultaneous certificate. Holding its seven common bounds, maximize the sixth bound, even if that position lies outside S. Compactness gives a maximum. We can choose ordered columns by simultaneous domination. Combining both columns into a single quadratic mean for each pencil yields the two signs. Now replace the columns by

    (p + t q, q − t p) / √(1+t²).

The seven common bounds are unchanged. The change in the sixth bound has numerator tL−t²D with L = 2p₁q₁−p₀q₂−p₂q₀ and D = (p₁²−p₀p₂)−(q₁²−q₀q₂) ≥ 0. Substituting t = L/(1+D) forces L = 0. These conditions constrain the choice of a witness for an admissible list. They do not establish admissibility of the negative prefix sums of every block-positive spectrum.

Run `bash replay.sh` here in a full checkout using Lean 4.33.1, leanchecker, [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and its dependencies on LEAN_PATH. See [verification.txt](verification.txt) for author checks.
