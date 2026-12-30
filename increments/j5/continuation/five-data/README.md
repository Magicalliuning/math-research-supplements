# Simultaneous partial certificates for a rational eight-entry test

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with constructing, checking and formalizing this example. The setting is the [two-triple characterization](../list-dual/README.md) of admissible lists in [a22886, Section 4](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex). For earlier six-level extremal spectra see [trureturing](https://the-omega-institute.github.io/trureturing-mdbook/Problems/wang-chen-song-2026-appt-extreme-six-levels.html). This result concerns simultaneous bounds on a real list.

[FiveData.lean](FiveData.lean) uses the eight numbers

    (40800000,69600000,89939950,75503950,55164000,28684001,−2636000,−43436050) / 101036000.

With the sixth numerator decreased by one, the full list passes using the pair (120,90,57) and (120,80,63) divided by the square root of their joint squared length. For the displayed list, omitting any one of the positions 1,2,5,6,7 permits a simultaneous bound on **all seven** other entries. The five explicit pairs are in `bank`. Their integer inequalities are strict on each retained entry. In particular, every subfamily of at most four entries passes. Each subfamily may use a different pair.

The checks use exact integer arithmetic and a proof connecting the integer expressions to the two real pencils. No external solver is used for verification. Whether one common pair serves all the entries requires a separate argument. Neither list has been shown to arise from a block-positive operator.

Run `bash replay.sh` in a full checkout with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and dependencies on LEAN_PATH. See [verification.txt](verification.txt) for the author checks.
