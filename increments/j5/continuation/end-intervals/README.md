# One scalar for the first and last two prefix bounds

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the mathematics, Lean implementation and verification. This refines [the two-triple criterion](../list-dual/README.md). For the underlying spectral families see [Pei Li and Bang-Hai Wang, supplement](https://zenodo.org/records/25472047), in particular their affine endpoint argument for 1611. The projection-list approach follows [a22886, Section 4](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex).

[ListInterval.lean](ListInterval.lean) proves `Qutrit.CommonList.end_iff` for **every subset** S of positions 1, 7 and 8 (one-based). A real list b is admissible on all APPT spectra tied outside S exactly when a single t in [0,1] satisfies the following inequalities for the requested positions.

    b₁ (1+t²)     ≤ t
    (1+b₇)(1+t²) ≤ 1+t
    (1+b₈)(1+t²) ≤ 1

The reverse construction `realize_end` uses a unit triple proportional to (1,t,0). Each individual test is satisfied throughout the interval between any two feasible parameters, as proved by `scalar_between`. The three positions share the same t. Lists do not have to come from a physical witness for this equivalence.

The statement does not prove feasibility of these scalar constraints for all block-positive witnesses. Run `bash replay.sh` here from a full checkout with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and dependencies on LEAN_PATH. See [verification.txt](verification.txt) for the author's checks.
