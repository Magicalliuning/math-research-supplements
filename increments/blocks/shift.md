# Equal-size integer blocks through 2n + floor(n/19)

Liuning Peng with OpenAI Codex, 29 December 2026.

[Savings.Shift.growing](ShiftRange.lean) proves [Denewade 2.27](https://doi.org/10.5281/zenodo.24852671) when 19(c−2n) ≤ n, with natural subtraction. Every admissible nonincreasing count vector on 0 through K gives exactly m integer blocks of n elements and sum c with the exact input inventory. The additional inequality is sufficient. The unrestricted problem remains open here.

This extends [the previous denominator 63](linear.md). The positive partition, two-price method and length-repair strategy follow work by @Alex-Bouchet on the [parent board](https://lefttosolve.com/p/finance-monotone-count-vector-blocks), particularly notes 3261366, 3262445 and 3265117. See [the proof through 2n](twice.md) for the earlier steps and references. No priority claim is made.

## Moving the cutoff

For c=2n+b with b≥1 put s=n+b≥20b. Keep an index i=v−1 for each v≥2. A row B of indices requires c−sum(B)−card(B) ones and has excess length max(0,s−sum(B)). Minimize total excess length among legal positive partitions.

Put h=floor(s/2)−b and T=6s−2b. Use two prices on indices, both equal to T for i≥s. The raw price is 4i+2.

* The first adds 2b to the raw price on 4b≤i≤h−b, and replaces it by 2s−2b+1 on h≤i<s−h. It keeps the raw price elsewhere below s.
* The second keeps the raw price below h and charges min(3s−b,6i−2b) on h≤i<s.

[ShiftPrice.lean](ShiftPrice.lean) checks prefix dominance over the raw price. The first bonus covers at least 4b+1 indices. The largest cumulative deficit in the middle interval is at most (2b+1)². For the second price the earlier start at h supplies the margin to pay for the clipped terms. Both prices thus have average charge at least T by monotonicity and the original moment identities.

## Repair with an extra multiset

If a long row contains at least two ones, a single exchange shows that deleting any index from any row leaves sum below s. Each price has an overcharged row because the long row costs strictly less than T.

[The first witness](ShiftBounds.lean) is a pair p≤q with p+h≥s and 4q+b+2≥3s. [The second](ShiftSecond.lean) consists of g,x,y and a possibly nonempty multiset Z. We have g≥h, 1≤y≤x, g+x<s, x+y<s and 8x+b+4>3s. If Z is nonempty then x≥h, sum(Z)≤2b and y≤2b. This last case matters when the two largest indices lie above the lowered cutoff.

Re-pair g with p and x with q. Send y to the long row, which returns a package Q of weight at most y made of values at most three. If Z is empty, split Q between the pairs. Otherwise place all of Q with g,p and all of Z with x,q. [ShiftTrade.lean](ShiftTrade.lean) verifies both capacities, the strict reduction of excess length, and the multiset identity for this simultaneous exchange. The low-unit argument of [the previous range](linear.md) still works at s≥20b, as checked in ShiftRich through ShiftThreeWay.

## Verification

A clean author replay with Lean 4.33.1 and Mathlib produced [source hashes and 13 axiom checks](shift-verification.txt). The argument uses integer inequalities and no finite enumeration. From this directory with the matching Mathlib on the Lean path run the following in a fresh copy.

```sh
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for f in Positive Savings Charge Donors ShiftPrice ShiftBounds ShiftSecond SplitThree ShiftSwap SplitRange ConditionalRepair Trade Layers Scan Fill Padding OddCore CombineLayers ShiftTrade ShiftRich OddPrice OddBounds OddDonors OddTriple OddTrade OneUnit ShiftMaxBad ShiftSupply ShiftThreeWay NoLoss Slots Route Response Demands Virtual Closure Positions Fixed Splice Fit ChenStep Length Prescribed Lift Twice ShiftRange ShiftCheck; do
  lean -o "$f.olean" "$f.lean"
done'
```
