# Sparse reserves for prescribed integer row sums

Liuning Peng with OpenAI Codex, 30 December 2026.

[ExchangeBank.initial](BankRange.lean) proves the exact conclusion of [Denewade 2.27](https://zenodo.org/records/24852671) under a sufficient condition on a short initial interval. The proof works for arbitrary counts, even if the remaining support has gaps. The simpler [binary_supply](BankRange.lean) formulation takes a multiset directly.

Choose natural a, positive r, and q = 2ᵃ. Write s = ceil(m/q). Assume

    K + 1 ≤ q (1 + r(r+1)/2)
    (a+2r)q ≤ K+1
    y_v ≥ 8s  for 0 ≤ v < (a+2r)q.

For example, with K=50,000, a=8 and r=20, only the first 12,288 labels need at least 8 ceil(m/256) copies each. For m divisible by 256 the multiplicity required at those labels is m/32. The theorem leaves m, n, the whole integer inventory and the prescribed sum c unchanged.

## Why the exchanges can all be made

[ExchangeBank.reserve](BankReserve.lean) uses two disjoint reserves per row. A reserve lets one select a packet of fixed cardinality with any sum in a common interval of integer length K. Reserve contents can vary by row, with constant total weight and size. Sort the remainder into columns of m entries each and distribute in reverse order of current loads as in [the pair argument](pairs.md). This produces deviations from c of at most K.

Take a current row A and an untouched row B on the opposite side of the mean. If A is over by d, exchange packets of sums b+d and b. Reverse those sums for a deficit. Row A is finished. Row B stays within K of the target and has an entire unused reserve. It takes the place of A. The [induction](ExchangeBank.lean) removes one full row at every step. It never needs the same physical entries in two exchanges, even if a value is repeated.

## Building the reserves

Set D=(a+2r)q−1. The differences w are 1,2,4,…,2ᵃ⁻¹ followed by q,2q,…,rq. At the zero-based position j of row i, take x=jq+(i mod q). Put the four actual entries x, x+w, D−x, D−x−w in the reserve. Each four contributes 2D. Choosing two entries gives D or D+w. The differences satisfy the [complete sequence inequality](BankWeights.lean), so the possible packet sums cover the entire [required interval](BankPacket.lean).

For each of the four positions in a group, a fixed label has at most s preimages. In the unreflected positions the label determines j and the residue of i, since the starting points of successive ranges are at least q apart. Reflection preserves this property. [BankCount.lean](BankCount.lean) counts the occurrences before any exchange. Two disjoint reserves per row therefore use at most 8s copies at any label.

## Verification

[Source hashes and axiom audit](banks-verification.txt). Author-side clean replay with Lean 4.33.1 and matching Mathlib. The unrestricted conjecture remains open here.

```sh
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for f in Fill PairReserves ExchangeBank BankPacket BankCount BankReserve BankWeights BankRange BankCheck; do
  lean -j1 -o "$f.olean" "$f.lean"
done'
```
