# Jointly admissible bounds for projection ranks one and three

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the mathematics, Lean proofs and verification. This work uses the admissible-list formulation from [a22886, Section 4](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex) and [Hildebrand’s two spectral tests](https://arxiv.org/abs/quant-ph/0502170). Compare the general spectral duality in [Johnston and Patterson, Theorem 5](https://arxiv.org/abs/1708.05901). No priority claim is made.

## A simultaneous test

Use descending unnormalized spectra x₁,…,x₉. A list b is admissible if the sum of (xᵢ−xᵢ₊₁)bᵢ over the eight gaps never exceeds x₉ on a nonnegative spectrum passing both Hildebrand tests. Lean uses indices starting at zero.

[CommonList.lean](CommonList.lean) proves that a pair of real numbers a,d can occur as b₁,b₃ in one admissible list **if and only if**

* 2a ≤ 1,
* d ≤ 1,
* whenever a < d < 3a, one has (d−a)² ≤ 4a(1−2a).

The theorem is `Qutrit.CommonList.fits_iff`. By `edge_iff` it is enough to test the single family (3−t²,1+t,1+t,1,1,1,1,1,1) for t ∈ [0,1]. In the other direction a single triple (1,1,t) produces an admissible list dominating both requested entries. In the interior case the construction uses t = (d−a)/(2a).

## A test for loss of joint feasibility

The endpoint triples give individually attainable values b₁ = 1/2 and b₃ = 1. Combining them in one list fails at t = 1/2. Only gaps one and three are positive and the bill is 9/8 against a budget of 1. `separate_failure` verifies feasibility of this spectrum and the exact bill in Lean. This rules out substituting independent choices of the list at the two ranks. It says nothing against absolute separability of the spectrum itself.

## Replay

From a full repository checkout run `bash replay.sh` here with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) on LEAN_PATH. The only project dependency is [Qutrit.lean](../../Qutrit.lean). The script checks source hashes, rebuilds in an empty directory and invokes leanchecker on each module. [Verification output](verification.txt) records the author checks. This is a partial result for [the full problem](https://lefttosolve.com/p/two-qutrit-absolutely-ppt-absolutely-separable).
