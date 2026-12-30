# Independent clean build of the two-mass upper bound

Liuning Peng · [ORCID](https://orcid.org/0009-0004-2819-1782) · 30 December 2026

The [unrestricted finite-game bound](../weighted) $\omega_2\le 575305062316/10^{12}$ has now also passed a fresh Lean 4.33.1 build starting at the physical game and rebuilding the [level-two certificate](../level2). This is a verification update. The upper endpoint and the [smaller written bound](../gram) are unchanged. The exact value remains open.

## Reduced memory replay

From a checkout containing the `increments/clone2` tree, run `lake env bash /absolute/path/to/split_replay/replay.sh` with Python 3 and a built Mathlib v4.33.1. It prepares a fresh source directory and uses one Lean worker with a memory limit of 7,800 MiB. The computation can take several hours. The [preparation script](prepare.py) emits a separate sparse namespace to keep the original and extended engines distinct. It checks the [SHA-256 list](inputs.sha256) for the level-two sources and their replay driver. The numerical coefficients, boundary tags and physical definitions are unchanged.

In six two-row checks the intermediate computation is split at one row. The first theorem verifies the first row against the incoming prefix. The second verifies the next row against the enlarged prefix. A third identity checks the exact merge against the previously supplied full integer tree. The proved `addChunkRows_append_merge_sparse` theorem then recovers the original two-row equality. See, for example, [block 0, chunk 43](chunks/Blk0_C43.lean). These smaller witnesses are auxiliary inputs checked in the Lean kernel.

## Scope of the run

The initial run reached its memory limit at block 0, chunk 43. A subsequent run reached the same limit at block 1, chunk 51. We kept successfully checked modules from this clean build after verifying their unchanged sources, split the affected checks and four similar ones, and continued in separate output directories. One path-resolution failure was corrected before compilation continued. No previously compiled author certificate was required in this build.

The completed build covers 439 Lean modules through the first certificate audit, then 4 [word-bound modules](../word_bound) and 5 [weighted modules](../weighted). All 390 chunk proofs, the five block merges, the final coefficient calculation and both upper-bound theorems passed. The three audits produced 39 axiom reports, including repeated checks, each confined to subsets of `propext`, `Classical.choice` and `Quot.sound`. The replay script packages these checks in a single run. The verification was performed in batches.

The earlier [source and attribution notes](../level2/README.md) apply. OpenAI Codex assisted with the split computation, proof adaptation, checking and documentation.
