# First rank-three square in the six-gap test

Liuning Peng (Magicalliuning), 30 December 2026. The projection argument and the external vertex multipliers are from [a22886, Section 4](https://github.com/a22886/low-dim-ASEP-APPT/tree/8bce4aa18923421a66d54f15960fe44b25f22a13). This is a Lean reconstruction. The integer control and factor witnesses were computed in our earlier AGY-assisted work. OpenAI Codex assisted with the literal format, build, reconstruction checks and documentation.

[PrefixesSixK3Sq00.lean](PrefixesSixK3Sq00.lean) proves `Qutrit.PrefixesSixK3.Sq00.sq_ok` for the square with lower corner (16,16) and side 8 on the grid of denominator 64. All five sections use the same four 74-entry corner vectors. In section order the numbers of control positions are 100, 36, 42, 42 and 100. The respective block sizes are

* 6 and nine blocks of size 2
* 7, 7 and 4
* 7 and 7
* 7 and 7
* 14

The conclusion is the exact finite `SquareOK` predicate from [the rank-three table](../stored-six/PrefixesSixK3Entries.lean). Each position satisfies `BernsteinCore.BlocksPD`. The check includes recomputing the coefficients and validating the integer factor bounds. Its proof uses only propext and Quot.sound. The literal elaborator constructs ordinary data terms. The kernel checks the numerical equalities.

This verifies one of the [19 squares](../rank3-grid/README.md). Establishing the other square checks and the passage to the continuous physical projection inequality are separate tasks.

## Replay

Use a full checkout, Python 3 and Lean 4.33.1 with leanchecker. Obtain the unmodified [multipliers.py](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/checks/multipliers.py) from the cited revision. The renderer verifies its digest and reads integer records without importing it.

    bash replay.sh /path/to/multipliers.py

The optional second argument `--sources-only` stops after checking the source and reconstruction hashes. See [verification.txt](verification.txt) for the author checks. No Mathlib dependency is needed.
