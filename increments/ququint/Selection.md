# A standalone three-direction reduction

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6), 29 December 2026.

[ThreeLine.lean](ThreeLine.lean) states the two steps directly in Weyl powers and proves their implication to the universal purity bound. Its only local import is the original problem's definitions. [Selection.lean](Selection.lean) proves the first step without a conjectural hypothesis and identifies the second step with the [three-direction test](HalfPlane.md).

* **Selection.** For each unit state there is another unit state of the same purity with total Weyl power 25 and nonzero vertical energy about $1/26$ bounded by $25(P-1/13)/26$. This uses the [minimum axis argument](Reduction.lean).
* **Open estimate.** Inside the vertical energy window $A<6/4225$, it suffices to bound the squared deviations about $1/25$ on the three specified shift directions by $12/625$ from below. The map exchanging the two sets of directions proves sufficiency. The [two-direction counterexample](PairWitness.md) explains the distinction from a version with only eight nonzero shifts.

This is a stronger sufficient route than restricting the original inequality to a minimum-energy basis. It discards the vertical remainder and requires the estimate separately on each half, without requiring the graph comparisons. Its converse has not been established.

For Lean 4.33.1 with Mathlib, use

```sh
bash replay.sh Energy Shear Bridge ParentData Global Deficit Rows Frame Minimum Variation Extremal HalfPlane ThreeLine Selection SelectionCheck
```
