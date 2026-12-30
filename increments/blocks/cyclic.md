# Correcting dense rows by bounded exchanges

Liuning Peng with OpenAI Codex, 30 December 2026.

[DenseRows.dense](CyclicRows.lean) is a sufficient condition for [Denewade 2.27](https://zenodo.org/records/24852671). Take nonnegative integers h, r, L satisfying

    K ≤ rL
    2h + 3r + L ≤ K+2
    (K+1)m ≤ hm + ∑ᵥ min(m, yᵥ).

The conclusion uses the full original inventory and exactly m blocks of n entries and sum c. In fact the proof of this criterion needs the two moments, monotonicity and m≥1, with no additional restriction on c. The general conjecture is still open here.

When y₀≤m take h=K+1−n. Then the last inequality is automatic, and it suffices to have 2n≥K+3r+L. For example K=100, r=6 and L=17 work for n≥68 under y₀≤m. The theorem also allows labels of multiplicity above m.

## Construction

Let P(v) be the number of input items strictly below v. In row i put

    floor((P(v+1)+i)/m) − floor((P(v)+i)/m)

copies of v. This is a cyclic deal of the sorted inventory. Its prefix counts telescope, and summing them over all i recovers P(v). The sums of any two rows differ by at most K because each of the K nontrivial prefix counts differs by at most one. The common target c lies between the extreme sums.

Monotonicity separates the labels of multiplicity at least m from the rest. Every row sees the first group of labels. In the second group it receives at most one copy of each. The truncated inventory bound gives at most h missing labels per row.

The repair itself, [DenseRows.equalize](CyclicRows.lean), is independent of monotonicity. Pick one current row and a fresh row on the other side of the mean. Move exactly the difference needed by the current row, which has absolute value at most K. Split that transfer into at most r swaps of differences at most L.

For a swap of size d there are K+1−d pairs (a+d,a). Each missing label in the two rows rules out at most one pair. Before the last swap the current row can have at most h+r+(r−1) missing labels, and the fresh one at most h+(r−1). The middle inequality leaves a valid pair. Both actual inventories are updated at every swap. The newly corrected row is set aside and its partner becomes the current row. Opposite signs ensure that its deviation is still at most K, and it is missing at most h+r labels. Induction finishes with one row, whose sum is forced.

The use of cyclic allocation is related to Denewade's proposition on two-valued layers. The exchange stage here permits wider input layers. No priority claim is made.

## Verification

[The source](CyclicRows.lean) imports [Fill.lean](Fill.lean), which contains the inventory and block definitions from @SkylerIreland. Use Lean 4.33.1 with matching Mathlib in a fresh directory.

```sh
lake env lean -j1 -o Fill.olean Fill.lean
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"; lean -j1 -o CyclicRows.olean CyclicRows.lean'
```

[Source hash and author-side axiom audit](cyclic-verification.txt).
