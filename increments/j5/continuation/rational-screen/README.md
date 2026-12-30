# A rational purity screen for the five-gap tests

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the derivation, Lean proofs and verification. This continues the [rational-mask alternative](../rational-masks) and the [centered witness bound](../amplified-wedge). See [Yi Yu, part E4](https://zenodo.org/records/25777180) and [a22886](https://github.com/a22886/low-dim-ASEP-APPT/tree/8bce4aa18923421a66d54f15960fe44b25f22a13) for related spectral comparisons. No priority claim.

Take an increasing rational witness spectrum of trace one and squared norm P<1, and let M be its largest entry. Put D=M(1−M), E=P−M−(1−M)²/8. The test `expensive` in [WedgeScreen.lean](WedgeScreen.lean) uses only the rational inequalities

    0 < E,      D < 96E  or  81(1−M)D² < 1024 M E².

Under the stated hypotheses it is equivalent to violating the centered bound for all its admissible real parameters. The proof chooses the ratio E/D when both polynomial alternatives fail.

The theorem `mask_screened` restricts the universal price comparison to rational witness spectra that pass this screen, have a strict product margin in the given unitary frame, and satisfy the trace, order and purity assumptions above. The screen alone does not imply realizability or negativity. The frame and product tests in this package are still over complex numbers.

In a full checkout run `bash replay.sh` here with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and dependencies on LEAN_PATH. See [verification.txt](verification.txt).
