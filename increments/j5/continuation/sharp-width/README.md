# Sharp worst-case size of a simultaneous gap test

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the proofs, rational examples and verification. The upper bounds use the rank argument of [Li and Wang](https://zenodo.org/records/25472047), Lemma 1. For prior work on the sharp six-level bound and its attainment see [trureturing](https://the-omega-institute.github.io/trureturing-mdbook/Problems/wang-chen-song-2026-appt-extreme-six-levels.html). This is a formulation about arbitrary real lists.

In [SharpWidth.lean](SharpWidth.lean) the proposition `Suffices S k` says that for every real list, passing the joint test separately on every subset of S of size at most k implies passing on S. The two exact thresholds are

| Allowed positions S | Smallest sufficient k |
| --- | ---: |
| All eight gaps | 5 |
| All except position six | 3 |

The theorem `sharp_both` combines [the endpoint descent](../list-width/README.md) with the explicit [five-position](../five-failure/README.md) and [three-position](../three-data/README.md) obstructions. Both examples even allow joint certificates on all remaining positions whenever one member of the obstructing set is removed.

This proves sufficiency for any list and sharpness over **arbitrary real lists**. It leaves open whether a smaller bound could hold for spectra realized by product-positive operators. The five-position obstruction is [strictly ordered with the correct trace and purity bound](../five-profiles/README.md), which are only necessary conditions for a physical realization.

Use Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with dependencies on LEAN_PATH. In a full checkout run `bash replay.sh` here. The [verification output](verification.txt) records author checks.
