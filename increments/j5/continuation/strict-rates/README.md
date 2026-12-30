# Rational strict separating prices at a fixed state

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with derivation and formal verification. The proof uses the [fixed-price lemmas](../fixed-price) and compares with the [earlier full rational reduction](../../RationalFilter.lean). No priority claim.

[QStrict.lean](QStrict.lean) starts with a decreasing trace-one APPT spectrum x and an actual witness with negative price in a unitary frame V. Keeping **both x and V unchanged**, one may choose the nine eigenvalues of the witness to be strictly increasing rational numbers of sum one, with squared norm below one and a positive uniform block-positivity margin. The price remains strictly negative.

To separate repeated eigenvalues while preserving block positivity, choose rational entries just above each original entry in successively offset intervals. Normalize by their sum, and then mix with a small rational identity shift. The two stages are paid for from the original strict negative price. The converse evaluates the resulting witness on the fixed orientation. Thus `fixed_regular_iff` tests failure at x with a rationally restricted witness spectrum. The frame may still be complex and no entangled APPT state is asserted.

In a full checkout run `bash replay.sh` here with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and its dependencies on LEAN_PATH. See [verification.txt](verification.txt).
