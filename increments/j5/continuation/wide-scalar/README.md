# Spectral pairing from a cubic moment and a residual estimate

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the derivation, Lean proofs and checks. This scalar argument is motivated by [Li and Wang's W333 estimate](https://zenodo.org/records/25471971) and the block estimates in [a22886, Section 5](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex).

[WideScalar.lean](WideScalar.lean) treats arbitrary finite real vectors. The main implications are as follows.

* If a vector has squared norm at most one and sum of cubes at least 89/100, its largest entry μ exceeds 94/100. The proof first forces μ ≥ 89/100. Each remaining entry is at most 46/100, giving the stronger estimate.
* For a vector w of squared norm P ≤ 1 and a unit vector s with w·s ≥ μ ≥ 94/100, one has ‖w−s‖² ≤ P+1−2μ. Therefore, wᵢ ≤ 59/100 implies sᵢ ≤ 16/17.
* If in addition P−μ² ≤ 12(1−μ)², then the squared distance is bounded by 13(1−P)². In particular (wᵢ+wⱼ)² ≤ 26(1−P)² at each distinct pair with sᵢ+sⱼ = 0.

The residual estimate here is an input. Its proposed use is with s equal to the ordered eigenvalues of the partial transpose of a pure projector and μ the largest eigenvalue of the transpose of the same operator whose spectrum is w. Arbitrarily assigning spectral data would not establish those operator hypotheses. This package alone does not exclude a realization of either [test list](../five-profiles/README.md).

Run `bash replay.sh` with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with dependencies on LEAN_PATH. See [verification.txt](verification.txt) for author checks.
