# Two normalized rational spectra on one selected face

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the derivation, formalization and checks. This combines the [rational-mask reduction](../rational-masks) with the [polynomial price screen](../rational-screen). Sources for the underlying comparison include Hildebrand, [Pei Li and Bang-Hai Wang](https://zenodo.org/records/25472047), [a22886](https://github.com/a22886/low-dim-ASEP-APPT/tree/8bce4aa18923421a66d54f15960fe44b25f22a13) and [Yi Yu](https://zenodo.org/records/25777180). No priority claim.

In [QNormalized.lean](QNormalized.lean), `unit_obstruction` proves that failure of the original two-qutrit spectral implication is equivalent to existence of a complex frame, two trace-one rational spectra and a selected mask. The witness realizes a strictly block-positive operator in this frame. Its spectrum is strictly increasing, its squared norm is below one and it passes the rational purity screen. The state spectrum has both pencils positive definite with exactly the five indicated positive gaps, including gap six. The two lists have strictly negative pairing.

The final condition is just a scalar inequality. The proof recovers nonseparability in the witness frame, so the obstruction no longer needs to contain nonseparability as a field. Existence of such rational spectra in an admissible common frame remains undecided.

Run `bash replay.sh` here in a full checkout with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with its dependencies on LEAN_PATH. See [verification.txt](verification.txt).
