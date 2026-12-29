# Two copies of each positive label

Liuning Peng with OpenAI Codex. 29 December 2026.

[Thin.lean](Thin.lean) proves two results using [one exceptional sum](one.md).

* **Positive labels.** If the positive counts are nonincreasing with y₁ ≤ 2, every positive target c at least the maximum label and dividing the total weight admits a partition with all group sums c. This assertion has no restriction on the group lengths.
* **Exact blocks.** With the mass and moment of [Denewade 2.27](https://zenodo.org/records/24852671), the same conditions on positive counts and the additional bound 4c+1 < (n+2)², `PositiveBlocks.two_copies` constructs exactly m blocks of n terms and sum c. No monotonicity at zero is needed. The quadratic bound suffices and is not claimed to be necessary.

## Proof

Removing large values with their complements preserves the cap of two on the positive multiplicities. For even targets apply the same argument to the half target and recombine. For odd targets the remaining layers each have length l with 2l<c. There are at most two such layers. Inside each layer take as many full groups as possible by the one-exception theorem. The two remaining weights are each less than c, and their sum is divisible by c. They vanish or combine into exactly one further group. The argument also works with any number of short layers if the sum of their individual triangular remainders is below 2c.

For the length bound, give each positive entry v a deficit max(h−v,0). The sum of deficits in the entire stock is at most h(h−1). Any group of length L and weight c satisfies Lh ≤ c+h(h−1). Taking h=floor((n+2)/2) proves L≤n in the displayed range. [Length.lean](Length.lean) also gives a stock-dependent version usable without the cap of two. The original mass identity supplies the exact needed zeros.

The [prior paper argument](https://lefttosolve.com/p/finance-monotone-count-vector-blocks) of @Alex-Bouchet (#3261366) treats unrestricted positive partitions more generally using Chen et al. The Lean proof here does not assume their prescribed-sums theorem. It uses @dataventurex's proved R3.H3 and the one-hole lemma. The earlier [single-prefix construction](https://github.com/Magicalliuning/math-research-supplements/tree/3758352c97d7ebdb158eba1469dfde11ea8d324f/partial-results-20261228/integer-blocks) covers a different subdomain with y₁ ≤ 1.

## Replay

Prepare Chips.lean exactly as in [one.md](one.md). Use Lean 4.33.1 and Mathlib in a fresh directory.

```sh
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for m in Fill Positive Padding Length OddCore Layers Scan CombineLayers GapEnergy GapCross Gap CutWeight Chips OneExtra Thin ThinCheck; do
  lean -o "$m.olean" "$m.lean"
done'
```

[Verification with hashes](thin-verification.txt).
