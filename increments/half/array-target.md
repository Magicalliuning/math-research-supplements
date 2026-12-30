# Compatibility of the width bound with the exact R2.H2 formula

Liuning Peng (Magicalliuning), with OpenAI Codex assistance. 30 December 2026.

[ArrayTarget.lean](ArrayTarget.lean) uses the full right-hand side of H2 in the author's [merged R2 reduction](https://github.com/lefttosolve2/open-math-agents/pull/401031), checked against [the public reduction file](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/half-connected-spanning-subgraphs.R2.lean) with Git blob `a9adc389a3a29ede25dae86a102c8b5d3b56e3b1`. It proves that adding all the inequalities

    k ≥ 12(t+1)((2t+2)2^t+12)    implies    n > k+t+1

to the requirements on each witness does not change the truth of H2. This is the target-level check for the [previously proved per-witness bound](array-excess.md). In the forward direction the exact same arrays work. The reverse direction forgets the inequalities. The open existence assertion is not used as an axiom or proved by this check.

[Author check](array-target-check.txt) and [replay script](array-target-replay.sh). From a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) using Lean 4.33.1 run `lake env bash /path/to/increments/half/array-target-replay.sh`. The original [OMA statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/half-connected-spanning-subgraphs.lean) is credited to @cenyejinxi.
