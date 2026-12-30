# Six ranks, four shared sections and one distinguishing coefficient

Liuning Peng (Magicalliuning), 30 December 2026. The projection test and mathematical data follow [a22886, Section 4](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex). The stored integer tables were generated in the earlier AGY-assisted Lean project. OpenAI Codex prepared the checks below, reviewed the scope and ran the Lean verification. This release contributes formal checks and makes no claim of priority for the underlying projection test.

## What was checked

The [earlier supplement](../../../2026-12-30/two-qutrits) contains the arithmetic libraries and the rank 1, 4 and 5 data. This increment adds the sparse projection entries for ranks 2, 3 and 6. [StoredSix.lean](StoredSix.lean) indexes the six ranks by k = 0,…,5, corresponding to rank k+1.

* `first_shared` proves equality of the first four complete sparse sections across the six ranks.
* `all_shapes` proves the exact row counts 48, 66, 56, 56 and 105, coordinate degree bounds (2,2), (4,4), (4,5), (5,4) and (8,8), and the bound 0 ≤ j < 74 for every stored multiplier index.
* `key_rank` reads the seventh multiplier entry of the first coefficient of the first row of the last section. At rank K the pair is (27,−18720 K). By `rank_unique` no two ranks share the entire last section.

The checks are about these stored finite tables. Identifying them with the analytic forms, verifying positivity on the full domain, and applying them to actual states require additional arguments. This is partial work on [the two-qutrit question](https://lefttosolve.com/p/two-qutrit-absolutely-ppt-absolutely-separable).

## Replay

Run `bash replay.sh` from this directory in the full repository with Lean 4.33.1 and leanchecker in PATH. These checks require no Mathlib modules. The script checks all source hashes, compiles into a new directory and replays each module. See [verification.txt](verification.txt) for the author's verification output. No third-party program is executed.
