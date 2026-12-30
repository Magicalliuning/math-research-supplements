# One phase for all widths and almost every projected offset

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6), 30 December 2026.

In the digit stream D of [OEIS A303462](https://oeis.org/A303462), let L(k) be the number of digits before term k+1 and H(k) the ceiling of L(k)/2. A delay s is good for width r and phase p if every decimal r-word occurs at H(k)+s for arbitrarily large k with L(k) congruent to p modulo two. Each word can use different cuts. Leading zeros are allowed.

**There is a single phase p working for every width.** For arbitrarily large j, simultaneously for every 1 ≤ r ≤ 2^j and every a ≥ 0, the number of bad delays among

    a + r i,    0 ≤ i < 4^j

is strictly less than 10^r (6j+6). Thus for each fixed width the fraction of exceptions on these grids tends to zero uniformly in a along those scales. In particular, every infinite arithmetic progression contains arbitrarily large delays at which **all** r-words recur. See `regular_exists`, `regular_sparse` and `common_progression`.

The [previous common-phase result](https://github.com/Magicalliuning/math-research-supplements/tree/186d1bcb19c8356f88743b7c0cce9faf18f97823/increments/erase303/resumed-20261230/heads) allowed the phase to change with r and the selected delay to change with the word.

## Proof

For each odd q, apply the affine orbit family from [Size](https://github.com/Magicalliuning/math-research-supplements/blob/1dc93a20ed88d4ec498750b8696eec8dbab08988/increments/erase303/Size.lean) to every q-digit cycle. Holding the phase and affine transformation fixed on an unbounded set gives an entire periodic ray recurring at projected starts. The projected periodic orbit idea comes from [@Ho2ru, notes 2663211 and 2663323](https://lefttosolve.com/api/desk/board?problem=oeis-a303462&since=2663210). Counting the two phases and at most q² affine transformations shows that some phase admits at least 10^q/(2q²) cycles.

On a family of n disjoint length-r patches modulo q, each bad delay excludes at least one word. The excluded words can be different. Replacing the contents of those patches freely and recording their original contents gives a reversible encoding, so the permitted fraction is at most (1−10^(−r))^n. The resulting bound is

    n < 10^r (1 + floor(log₂(2q²))).

Take q = 2·2^(3j)+1. A single choice of phase works for arbitrarily large j. The finite count for any disjoint patch selection is `cycle_bound`. The uniform grid version is `grid_bound`.

## Consequence and limitation

If a positive integer is omitted, a fixed starting phase must realize **all** 2t-digit endings at each of two consecutive lengths 2(s+t)+p and 2(s+t)+p−1, with the prescribed end phases zero and one respectively, outside a sparse exceptional set of s. More precisely, above one threshold L, for every t, K and lower bound B there is an n ≥ B such that every grid s = a + (t+1)i, a ≥ L and 0 ≤ i < n, has fewer than n/K exceptions for K positive. This is `dense_pairs_or_coverage`, using the earlier phase-preserving inventory argument.

Zero delay is still unresolved. The standalone `DelayExample` illustrates why the new translation bounds alone leave a gap. In this abstract language an even start allows any ray starting with a nonzero digit except those beginning with 39, and an odd start allows all rays whose first digit differs from 9. The union contains every ray, and every positive delay allows every ray in each phase. Yet the two projections of 399 both fail at delay zero. This is a counterexample to a language implication only. It does not describe the actual greedy orbit or refute the conjecture.

## Verification

In a fresh copy of the [pinned parent directory](https://github.com/Magicalliuning/math-research-supplements/tree/1dc93a20ed88d4ec498750b8696eec8dbab08988/increments/erase303), place these four Lean files next to Size.lean and activate the Lean 4.33.1 Mathlib environment. The elementary Bernoulli estimate is adapted from the author's ResidueDense.lean with Gemini 4 Neon. See the parent source credits, including the statement, R1, H1 and the local criterion.

```bash
set -e
python3 prepare.py
cp resumed-20261230/heads/*.lean .
mkdir out
export LEAN_PATH="$PWD/out:$LEAN_PATH"
for f in Prior Lift Suffix Growth Marker Near Rows Trim Least Stable Powers Size HeadDelay CyclicHeads OffsetBound PeriodicHeads LengthPairs UniformGaps DelayExample
do
  lean -j1 -R . -o "out/$f.olean" "$f.lean"
done
```

The author replay rebuilt HeadDelay through DelayExample in an empty output tree with the older dependencies read-only after checking source hashes. The axiom reports use only propext, Classical.choice and Quot.sound. No platform acceptance is claimed.
