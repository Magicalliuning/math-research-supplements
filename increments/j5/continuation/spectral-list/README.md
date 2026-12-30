# The two-triple equivalence in the original spectral problem

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the mathematics, Lean proof and checks. The two real pencils are from [Hildebrand](https://arxiv.org/abs/quant-ph/0502170). Compare [Johnston and Patterson, Theorem 5](https://arxiv.org/pdf/1708.05901#page=20), [Li and Wang](https://zenodo.org/records/25472047) and [a22886, Section 4](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex). The mathematical target is the [two-qutrit problem](https://lefttosolve.com/p/two-qutrit-absolutely-ppt-absolutely-separable). No priority claim is made.

[ListSpectral.lean](ListSpectral.lean) connects the [exact dual](../list-dual/README.md) to [Qutrit.Problem](../../Qutrit.lean). Keep a 9-column complex unitary frame V and an increasing trace-one real vector w for which V diag(w) V† is nonnegative on every complex product vector. Form b from the negative prefix sums of w.

* `mask_iff` applies to any set S of allowed spectral gaps of the state. Every feasible spectrum with these restrictions has separable orbit if and only if every such pair V,w admits two triples meeting the simultaneous bounds on S.
* `full_iff` retains the full original state spectrum and the original product-vector condition. The nonnegative triples may depend on the witness. They may not be changed from one gap to another.
* When the sixth and seventh state eigenvalues coincide, `tied_iff` requires just one nonnegative unit triple.
* If a genuine pair V,w fails the test, `return_orbit` supplies a descending nonnegative spectrum of sum one, positive least entry, both pencils positive semidefinite, and only the allowed gaps. The same V yields a strictly negative price and a nonseparable orientation.

The remaining task is to prove that all such witnesses pass. A bare ordered real vector is insufficient for the reverse implication. [Earlier work in this repository](../../README.md) connects the spectral question to all unitary conjugations of density operators.

Run `bash replay.sh` in a full checkout with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and dependencies on LEAN_PATH. See [verification.txt](verification.txt) for author checks.
