# From a single prescribed-sums partition to c ≤ n

Liuning Peng, with OpenAI Codex. Formalization of the layer scan in @Alex-Bouchet's [parent board note 3261366](https://lefttosolve.com/p/finance-monotone-count-vector-blocks), using the [odd target reduction](odd.md).

[ChenStep.lean](ChenStep.lean) proves `PositiveBlocks.long_rows_of_prescribed : Prescribed → LongRows`. The premise expresses [Chen, Fu, Wang and Zhou, Taiwanese J. Math. 9(4), Theorem 1.1 (2005)](https://doi.org/10.11650/twjm/1500407887) for the set {1,…,l}. Here demands may include zeros, which designate empty parts. Deleting those and sorting the remaining demands gives the classical statement for two or more parts. A single positive demand just takes the entire set.

**Scope.** The cited theorem is an explicit premise. This edition does not include a Lean proof of it. The smaller premise `OneLayer` suffices on its own. It permits q equal demands c>2l and four exceptional demands, at most one of which may be both positive and less than l. [CombineLayers.lean](CombineLayers.lean) proves the implication from that smaller premise. These implications concern the subproblem c ≤ n.

## Allocation invariant

In the odd core, write the positive inventory as layers {1,…,l} in nondecreasing order of l. Each has 2l<c. The beginning of a layer may need to finish two partially filled groups with demands a and b. At most one demand is positive and smaller than l. If there are two unfinished groups, the layer has enough weight to finish both. When one of those two demands is small, at least l units remain after finishing both.

If the layer cannot complete a single open group, place it all in that group. Otherwise take full groups and one final remainder r. A conflict requires two positive small demands, one at the start and one at the end. There is then at least one full group. If the next layer has length j, redistribute the full demand and r into c−j and j+r when c−r≥2j, and into l and c+r−l otherwise. The two complementary demands satisfy the invariant for j. A conflict in the final layer contradicts divisibility.

[Layers.lean](Layers.lean) checks the arithmetic, including the small-length boundary. [Scan.lean](Scan.lean) proves the induction with the actual multisets. No independent replay or upstream acceptance of this implication is claimed.

## Reproduction

Use the same environment as the [odd target proof](odd.md). [Clean author replay and axiom audit](scan-verification.txt).

```sh
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for m in Fill Positive Padding OddCore Layers Scan CombineLayers ChenStep ScanCheck; do lean -o "$m.olean" "$m.lean"; done'
```
