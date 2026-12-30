# A uniform range below n = 2K−1

Liuning Peng with OpenAI Codex, 30 December 2026.

[Reserves.seven_fourths](TailMain.lean) proves the original integer conclusion of [Denewade 2.27](https://zenodo.org/records/24852671) for all admissible m and c under the following sufficient bounds on an integer r.

    3 ≤ r,   K+1 ≤ r²,   12r ≤ K+14,   7K+4r ≤ 4n.

For example K=256, r=17 allows every n≥465. For large K take r just above its square root. The more flexible `Reserves.combine` also permits unequal parameters in the [dense inventory criterion](cyclic.md).

## How much of the upper tail is needed?

Group the positive entries into m bags of weight c as in [the positive grouping proof](PrescribedSums.md). Minimize the sum of the squared lengths. For any threshold t≥1 and any two final bags A and B the [one-sided exchange](TailTrade.lean) gives

    |A| < |B| + t + Σ_{v in B} max(v−t,0).

The sum counts multiplicities. Indeed every entry of B is at most the last two terms. The irreducible pair bound of Sahs, Sissokho and Torf, [Theorem 1](https://arxiv.org/abs/1212.2690), gives an exchange decreasing the energy if the inequality fails. This localizes the [uniform length estimate](trades.md) to B.

If A were too long then summing in B would imply

    y₀ + 2m ≤ tm + Σ_{v>t} (v−t)y_v.

For 1≤t≤K, reflection on t+1,…,K and monotonicity bound the last sum by (K−t+1)/2 times the number of entries above t. [TailStock.lean](TailStock.lean) rules out a long bag whenever at most m entries are above t and K+t ≤ 2 floor(y₀/m)+2.

## When more than m entries are above t

Use [the earlier reserve tests](reserves.md) first. Let u=floor(y₀/m) and t=2u+2−K. Outside those tests the displayed hypotheses ensure 1≤t≤K. Let a be the largest label with at least m copies. If a≥2r−1, use the [quadratic reserve](pairs.md). Otherwise leave a complete batch of label a in the remainder when extracting full batches.

A sorted chunk of m residual entries has width at most max(a+1,K−t). A wider interval straddling a would contain the entire reserved batch in its interior. Above a, its interior counts dominate the upper tail by monotonicity, so again they cannot fit. See [TailWindow.lean](TailWindow.lean).

If the clipped inventory is large, cyclic assignments already solve the problem. Otherwise the number of residual chunks is small. The bound on their width now lets the extracted batches correct the spread to one. Integrality of the mean makes the resulting sums equal. [TailReserve.lean](TailReserve.lean) and [TailMain.lean](TailMain.lean) check these steps, including all floor operations.

The grouping and reserve arguments build on the work of @Alex-Bouchet and on the prescribed-sums theorem of Chen, Fu, Wang and Zhou. The unrestricted conjecture remains open here.

## Verification

[Source hashes and axiom audit](tail-verification.txt). Author-side clean replay with Lean 4.33.1 and matching Mathlib.

```sh
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for f in IrreducibleTrade BalanceLengths Slots Route Response Demands Virtual Closure Positions Fixed Splice Positive Layers Fit Scan Fill Padding OddCore CombineLayers ChenStep Length Prescribed ZeroRoom PairReserves ReserveRange TailTrade TailStock TailWindow CyclicRows TailReserve TailMain TailCheck; do
  lean -j1 -o "$f.olean" "$f.lean"
done'
```
