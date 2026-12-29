# Two nonadjacent missing integers

Liuning Peng with OpenAI Codex, 29 December 2026.

From {1,…,N} remove r and t, where 1 ≤ r, r+1 < t and t ≤ N. Partition what remains into m groups, allowing empty groups. Assume m≥1 and that the total is at least Nm. [Hole.Two.gapless](TwoGaps.lean) proves that every partition minimizing the sum of squared group sums has gapless group sums. In particular a gapless partition exists.

This auxiliary theorem extends the [one-hole result](Gap.lean). The equalization by two permutations in [the one-demand construction](one.md) requires such a gapless list. The present result concerns the balancing stage. Selecting the exceptional parts of a prescribed-sums partition is a separate question.

## Why two exchanges suffice

Suppose there is a gap between low rows with sums at most l and high rows with sums at least l+2. Across such a cut, a smaller low label and a larger high label must straddle a missing integer. Otherwise, along consecutive labels one could swap adjacent values and decrease the energy. For this observation, the label zero can be supplied without consuming a slot.

Swapping the two labels on either side of a missing integer across the cut preserves energy and reverses the sides of those two rows. The remaining entries in the two rows have equal weight. Any two entries from opposite remainders must straddle the upper hole t since each becomes high in one of the two configurations and hence exceeds r.

If a high row contains a label strictly between the holes, one can exchange across r. The mean bound rules out empty remainders, which would force all high rows to be singletons. Orient the exchange so the low remainder lies between the holes and the high remainder above them. Now an exchange across t is also available.

[TwoConflict.lean](TwoConflict.lean) rules out both orientations for this second exchange. If its high remainder is above t, comparing the two high remainders after each possible exchange forces both to be in the same row, incompatible with the lower boundary label there. If its high remainder lies in the middle, the two exchanges act on disjoint rows. Applying both reverses the ordering of a low and a high label within the middle interval. The unit exchange bound forbids this.

Thus no high entry is in the middle. Exchanging across t is now the one-hole argument again.

## Limit

[Hole.three_missing](ThreeObstruction.lean) refutes the extension to three nonadjacent omissions. Delete 1, 4 and 7 from {1,…,8}. The weight of {2,3,5,6,8} is 24. Two gapless sums would have to be 12 and 12. The Lean kernel checks directly that no submultiset has weight 12. The counts do not satisfy the monotonicity assumption of Denewade 2.27.

## Reproduction

Use the Lean 4.33.1 and Mathlib environment of the other modules. [Verification with input hashes](two-verification.txt).

```sh
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for m in Positive GapEnergy GapCross Gap TwoSwitch TwoConflict TwoGaps ThreeObstruction TwoCheck; do
  lean -o "$m.olean" "$m.lean"
done'
```
