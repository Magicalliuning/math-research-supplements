# One exceptional demand

Liuning Peng with OpenAI Codex, 2026-12-29.

[PositiveBlocks.one_extra](OneExtra.lean) proves that if l(l+1)/2=cq+r and c>2l, then {1,…,l} splits into a part of sum r and q parts of sum c. The inputs are natural numbers. An empty part is allowed when r=0. There is no bound on r. The proof uses neither a prescribed-sums assumption nor the unrestricted grouping conjecture.

The conclusion is a special case of the classical prescribed-sums results discussed by [Chen, Fu, Wang and Zhou, Section 1, item 2](https://doi.org/10.11650/twjm/1500407887). This contribution is a Lean proof using a different route. It handles one of the configurations needed in the [layer scan](scan.md). Several exceptional demands on the same layer are still outside the theorem.

## Argument

For positive q, reserve the top 2q integers as two consecutive runs of length q. Their mean contribution per group is 2l−2q+1. Write t=c−(2l−2q+1), so t≥2q. From the remaining labels select total weight qt by taking the shortest initial interval {1,…,s} of sufficient weight and deleting the exact excess if positive. The choice of s implies s≤t. All unused labels form the exceptional part.

The [one-hole lemma](Gap.lean) now gives q groups with gapless sums. Two permutations of the reserved runs equalize those sums by [@dataventurex's R3.H3 theorem, PR 395130](https://github.com/lefttosolve2/open-math-agents/pull/395130). When q=1 the identity permutations suffice. Positivity of c ensures that the number of equal-sum groups in the `Pack` conclusion is exactly q, via `Pack.index` and the total weight.

## Replay

Use Lean 4.33.1 with Mathlib, as for the other modules. In a clean directory, point OMA at a checkout of [the pinned upstream revision](https://github.com/lefttosolve2/open-math-agents/tree/96f7ff5f5337f95c536b586f910b2c139a895a8e) containing the R3 reduction and the R3.H3 proof. [make_chips.py](make_chips.py) checks both source hashes and joins only the H3 definition with its original proof. It writes a fresh Chips.lean.

```sh
python3 make_chips.py "$OMA"
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for m in Positive Layers GapEnergy GapCross Gap CutWeight Fill Padding Chips OneExtra OneCheck; do
  lean -o "$m.olean" "$m.lean"
done'
```

[Clean author replay and axiom output](one-verification.txt), including the upstream permutation theorem.
