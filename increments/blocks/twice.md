# Equal-size blocks for c ≤ 2n

Liuning Peng, with OpenAI Codex. 29 December 2026.

[**Savings.twice**](Twice.lean) proves the block conclusion of [Denewade 2.27](https://zenodo.org/records/24852671) throughout **K ≤ c ≤ 2n**, for all admissible n and m. The Lean statement requires nonincreasing natural counts, total size nm and total weight cm. It gives exactly m multisets of size n, with all entries ≤K and each sum equal to c. Their multiset sum equals the given inventory. No support-width restriction or divisibility by individual multiplicities is used.

This formalizes the length-repair approach reported by @Alex-Bouchet, especially [parent board](https://lefttosolve.com/p/finance-monotone-count-vector-blocks) notes 3261366, 3261370 and 3262445. The convention for the second price at the midpoint is slightly different. The earlier [positive partition proof](long-rows.md) uses Chen, Fu, Wang and Zhou's single-set theorem, which is proved within the Lean development. The mathematical range was claimed previously on paper. This is an author-checked formalization. The unrestricted conjecture remains open here.

## Proof structure

For n<c write s=c−n. Remove zeros and begin with the proved positive partition. Store every nonunit value as p=v−1. A row of stored indices has effective weight equal to their sum d plus their count. This weight is at most c. Restore the row to weight c with ones. Its positive length is c−d. Thus the loss of a row is max(0,s−d).

[Minimize total loss](Savings.lean). If a row has positive loss, c≥2s guarantees that its supply of ones is at least its largest positive entry. A trade can absorb any nonunit using at least two of its entries. Hence in a minimum with positive loss, deleting any stored index from any row must leave sum below s.

[Two prices](Charge.lean) force specific rows. The baseline 4p+2 has total at least 2(c+s)m by y₀≥y₁. Both prices replace the baseline by 2(c+s) for p≥s. Below s the first leaves it unchanged. The second changes it at 2p+1≥s to the smaller of 3s and 6p, using 8 at p=1 when s=3. The prefix inequalities and monotone counts give the same lower bound for each total. A positive-loss row is strictly below that average bound for both prices.

[Donors.lean](Donors.lean) and [NoLoss.lean](NoLoss.lean) force a pair and a triple over the respective bounds. [Trade.lean](Trade.lean) recombines the five indices into two adequate pairs, moving the extra index to the deficient row and reassigning the returned entries. This lowers total loss, a contradiction. [Lift.lean](Lift.lean) and [Twice.lean](Twice.lean) restore the exact numbers of ones and zeros and the original indexing.

## Verification

Use a clean directory in Lean 4.33.1 with Mathlib. The modules do not require Chips.lean or the upstream repository.

```sh
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for f in Slots Route Response Demands Virtual Closure Positions Fixed Fill Positive Padding Length OddCore Layers Scan CombineLayers ChenStep Splice Fit Prescribed Savings Charge Donors Trade NoLoss Lift Twice TwiceCheck; do
  lean -o "$f.olean" "$f.lean"
done'
```

[Source hashes and axiom report](twice-verification.txt).
