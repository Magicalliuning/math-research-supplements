# From a pair of fourth moments to a large eigenvalue

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the proof and verification. The joint fourth-moment lower bound is motivated by [a22886, Section 3](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex). This package verifies the scalar steps. The operator connection requires a separate argument.

[FourthPeak.lean](FourthPeak.lean) works with real vectors on any finite index set. Suppose w,y have entries at least −1/2 and a common squared length P between 199/200 and 1. Assume wᵢ ≤ 59/100 for every i, and

    Σ wᵢ⁴ + Σ yᵢ⁴ ≥ 10P²/9 − 2(1−P)².

Then Σ yᵢ⁴ > 3/4 and max yᵢ > 12/13. The proof bounds the fourth moment after removing its largest entry from y and keeps the contribution of that entry exactly.

The lemma `force_weight` also handles the corresponding upper bound in an inner-product comparison. If ‖w‖² ≤ 1, ‖z‖² = 1, w·z ≥ 12/13 and wₖ ≤ 59/100, then zₖ ≤ 16/17. The proof treats coordinate k separately before summing the other squared differences.

For the two-qutrit application y must be the spectrum of the partial transpose of the same matrix that yields w. This package makes no claim of joint realization.

Run `bash replay.sh` here in a full checkout with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and dependencies on LEAN_PATH. See [verification.txt](verification.txt) for the author checks.
