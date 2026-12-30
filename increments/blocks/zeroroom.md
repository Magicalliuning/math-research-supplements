# A zero allowance for the original inventory

Liuning Peng with OpenAI Codex, 30 December 2026.

[BlockTrade.enough_zeros](ZeroRoom.lean) proves the original integer partition whenever y₀ ≥ (K−2)(m−1), with natural subtraction. No comparison between the number of zeros and the number of ones is needed. Only the multiplicities on 1 through K must be nonincreasing. The target c is unrestricted above K.

Use the positive grouping theorem [PositiveBlocks.positive_all](Prescribed.lean), from the [layer scan and prescribed sums](PrescribedSums.md), and apply the [bounded-length exchange](trades.md) before distributing exactly the original zeros. This gives m blocks each of n entries and sum c. As an immediate corollary, [BlockTrade.sparse](ZeroRoom.lean) applies when y₁≤m and 2K≤n+2, since the total positive inventory then contains at most Km entries.

The unrestricted problem [Denewade 2.27](https://zenodo.org/records/24852671) remains open here. The sharpness example in [SharpLength.lean](SharpLength.lean) concerns arbitrary positive inventories and fails the monotonicity hypothesis.

## Verification

[Source hashes and author-side axiom checks](zeroroom-verification.txt). From a fresh copy with Lean 4.33.1 and matching Mathlib run

```sh
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for f in IrreducibleTrade BalanceLengths Slots Route Response Demands Virtual Closure Positions Fixed Splice Positive Layers Fit Scan Fill Padding OddCore CombineLayers ChenStep Length Prescribed ZeroRoom ZeroRoomCheck; do
  lean -j1 -o "$f.olean" "$f.lean"
done'
```
