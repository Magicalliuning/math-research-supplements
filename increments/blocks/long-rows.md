# The c ≤ n branch of Denewade 2.27

Liuning Peng with OpenAI Codex, 29 December 2026. Author-side Lean 4.33.1 proof.

[Prescribed.lean](Prescribed.lean) discharges the one-layer premise of the earlier [scan](scan.md). It establishes these results with no additional mathematical premises.

* `PrescribedSums.chen_fu_wang_zhou` proves the classical [Chen–Fu–Wang–Zhou Theorem 1.1](https://doi.org/10.11650/twjm/1500407887) in the form `PositiveBlocks.Prescribed`. Given nonnegative demands totalling 1+⋯+l with at most one positive demand below l, the set {1,…,l} splits into groups with these sums. A zero demand receives an empty group.
* `PositiveBlocks.positive_all` proves the equal-sum grouping result without a length bound for any nonincreasing positive counts whose weight is divisible by the target c and whose labels are at most c. This uses the layer scan of @Alex-Bouchet, [parent note 3261366](https://lefttosolve.com/p/finance-monotone-count-vector-blocks).
* `PositiveBlocks.all_long_rows` proves the original [Denewade 2.27](https://zenodo.org/records/24852671) for **every c ≤ n**, including the original m groups, multiset, cardinalities and sums. `LongRows` is defined in [OddCore.lean](OddCore.lean). No short-support restriction is used.
* `PositiveBlocks.stock_solution` works whenever some natural h satisfies c + ∑_{i=1}^K yᵢ max(0,h−i) < (n+1)h, with monotonicity only on the positive counts. The inequality bounds the length of every positive group by n. The precise number of available zeros then suffices.

The general case with shorter rows remains open here. The contributions are Lean formalization and a counting argument in the proof of a published theorem. No claim of priority for the classical theorem or for the positive grouping result is made.

## Proof of the single-set result

Reserve one positive demand for all leftover elements, choosing the small demand when present. Remove zero demands and give a demand of size l the singleton l whenever possible. Each such step decreases the number of remaining requests. With k remaining requests all greater than the largest label N, their total below N(N+1)/2 implies 2k < N.

The [two-list comparison](response.md) and [finite closure](PrescribedSums.md) realize these k requests together with some auxiliary labels as sums of pairs. Each auxiliary label occurs once in the demand list and once in the inventory. [Splice.lean](Splice.lean) substitutes the group of that sum into the group using that label. They are distinct, because every group contains at least two positive entries. This removes one occurrence on each side and preserves the other sums. [Fit.lean](Fit.lean) bounds the real inventory by {1,…,N}. The reserved demand takes exactly the remaining elements, and induction recovers the requested indexing even with repeated demands.

## Reproduction

Use Lean 4.33.1 and Mathlib. Start in a fresh directory with the sources below. No upstream proof modules or external generators are needed.

```sh
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for f in Slots Route Response Demands Virtual Closure Positions Fixed Fill Positive Padding Length OddCore Layers Scan CombineLayers ChenStep Splice Fit Prescribed FullCheck; do
  lean -o "$f.olean" "$f.lean"
done'
```

[Clean author replay with SHA-256 and axiom report](full-verification.txt). All seven listed declarations have only propext, Classical.choice and Quot.sound.
