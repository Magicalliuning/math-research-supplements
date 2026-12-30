# Exact phase labels for the 18 projection blocks

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the mathematics, Lean implementation and verification. The 18 basis groups and the intended phase and swap reduction come from [a22886, Section 4](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex), via the [earlier AGY-assisted symbolic builder](../../../2026-12-30/two-qutrits/PrefixesPoly.lean).

## The finite calculation

[PrefixPhaseData.lean](PrefixPhaseData.lean) uses three rational complex phases 1, (3+4i)/5 and (5+12i)/13. After clearing the common denominator 65⁴, the phases of matrix entries are encoded as pairs of integers.

* `groups` checks the real phase label of every stored item, its legal indices, sign and parity, and the zero imaginary component in the fixed blocks.
* `distinguish` separates any two groups by unequal real labels, opposite swap parities, or opposite conjugation signs at the fixed label.
* `cover` and `occurrence` check the finite index coverage up to reversal and swap. Off-diagonal coordinates either have nonzero imaginary phase or are represented by an imaginary generator.

These claims concern exact integer data. Real linear spanning, invariance of the intended forms, and the application to positive semidefinite blocks are additional steps. This is a partial check for [the two-qutrit question](https://lefttosolve.com/p/two-qutrit-absolutely-ppt-absolutely-separable).

## Replay

Use Lean 4.33.1 and leanchecker in PATH. Run `bash replay.sh` here in a full repository checkout. No Mathlib modules are needed. See [verification.txt](verification.txt) for the author checks.
