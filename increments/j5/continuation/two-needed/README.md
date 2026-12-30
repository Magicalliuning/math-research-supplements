# A rational list requiring both Hildebrand orders

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the construction, Lean proof and verification. This tests the sharpness of the [two-triple criterion](../list-dual/README.md) for general real lists. References are [Hildebrand](https://arxiv.org/abs/quant-ph/0502170), the spectral duality in [Johnston and Patterson, Theorem 5](https://arxiv.org/abs/1708.05901), and the admissible-list formulation of [a22886, Section 4](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex).

## Exact example

[TwoNecessary.lean](TwoNecessary.lean) uses the two triples p = (119,91,68) and q = (294,221,170). Add their unnormalized prefix charges in the two respective orders and divide by the combined squared length 191243. The resulting list is admissible. Even if only positions 1, 2, 5 and 6 are retained, no single real unit triple in either order dominates it there. The main result is `Qutrit.CommonList.two_needed`.

The separating calculation uses the ordered spectrum

    (1462, 1428, 735, 735, 735, 588, 578, 578, 578).

Both Hildebrand forms are sums of two explicit squares. The list exhausts the budget 578. A dominating single triple would have to annihilate its own pencil, and equality at the positive first gap would force its first charge to be 75803/191243. Neither kernel gives that value. All comparisons in the proof are exact.

The example concerns the real dual region. It does not show that the list is realized by the negative prefix sums of one block-positive quantum witness. It therefore does not give an entangled absolutely PPT state.

## Replay

In this directory of the full repository run `bash replay.sh` with Lean 4.33.1 and leanchecker in PATH, and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and dependencies on LEAN_PATH. See [verification.txt](verification.txt) for the author checks.
