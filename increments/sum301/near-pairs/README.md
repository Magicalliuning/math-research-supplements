# A301743 · Approximating the attained set by decimal intervals

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6), 30 December 2026. Apache-2.0. The [original question](https://oeis.org/A301743) is by Eric Angelini and Jean-Marc Falcoz. **The permutation conjecture remains open.**

## One initial sample works at every later scale

[BlockApproximation.lean](BlockApproximation.lean) proves an unconditional statement about the actual greedy sequence. For every positive integer K and every minimum width N, there are k ≥ N and M ≥ 12 with the following property. Store all distinct decimal prefixes b < 10ᵏ of the terms at zero-based indices in [12,M). Include 0 as the empty prefix. For each n ≥ k take the union of

* the intervals [b · 10ⁿ⁻ᵏ, (b+1) · 10ⁿ⁻ᵏ) for the stored b,
* the first twelve values.

This union contains every attained value below 10ⁿ. At most 10ⁿ/K elements of the union lie outside that target set, even counting seed values above the cutoff. The dictionary and the sample length are fixed before choosing n. No positive density is needed. This gives neither a computable stopping rule for M nor an estimate relative to the number of attained values.

For the proof, minimize the integer part of a scaled prefix density over a tail of widths. The projected count then differs little from the actual prefix count at every larger scale. The [term–prefix comparison](../TermDensityDichotomy.lean) by Liuning Peng with Antigravity controls the remaining loss. A finite maximum of witness times realizes the dictionary.

## Verification

The [six theorem checks](AuditBlockApproximation.lean) used Lean 4.33.1 and only propext, Classical.choice and Quot.sound. Run `lake env bash /path/to/near-pairs/replay.sh` from a matching Mathlib project. The script imports the earlier [residue argument](../dec30-residue/ResidueEscape.lean) with its parent import renamed to the local Window module. See [the upstream sources and credits](../README.md), [LICENSE](../LICENSE) and [NOTICE](../NOTICE).

## Counting only the first ten differences

[TenPairs.lean](TenPairs.lean) gives an unconditional two-level inequality. Let H(n) count the attained values below 10ⁿ and A(n) the post-seed prefixes below 10ⁿ. Let J(n) count pairs of attained values x < y with x < 10ⁿ and 1 ≤ y−x ≤ 10. There is no cutoff on the right endpoint.

For every j+2 ≤ n,

    H(j+2) ≤ A(j) + 5 H(j) + 112 + 2 J(n).

Remove the first twelve values and the values below 100. Mark each left endpoint with a forward neighbour at distance at most ten. Discard marked values and then values whose parent under division by ten was marked. The two rounds cost at most J(n) each because survivors of the first round have distinct parents.

In a block of one hundred, at most one remaining value has nonzero units. Otherwise the two distinct parents would be attained, unmarked and at distance at most nine. The remaining multiples of ten occupy at most five positions by separation. If the hundred-prefix is absent as a value, the tens digit must be zero, leaving at most one survivor in the entire block. This gives one label per prefix and five more per attained prefix.

The [audit](AuditTenPairs.lean) checks the finite estimates and their application to the actual sequence. The optional script [near_checks.py](near_checks.py) accepts the original [table by Lars Blomberg](https://oeis.org/A301743/b301743.txt). It replays the queue and checks the bounds at 56 finite scales. The sparse family in the script only tests the guarded-cut hypothesis.

## Unconditional stability under small moves

[Displacement.lean](Displacement.lean) gives a uniform translation estimate. For every K there is C such that if S consists of attained values below X and an injective map on S moves each member by at most h to a missing value, then

    K |S| ≤ X + C (h+1).

The map can depend on X. A move out of an interval from the finite approximation charges one of at most h positions at either end. Moves staying inside charge distinct errors of the approximation. In particular a shift of size o(X) sends only o(X) values below X out of the attained set. The estimate is absolute and allows density zero.

## Excluding exceptionally sparse counts at one cutoff

[TenGrowth.lean](TenGrowth.lean) uses only a single observed bound on the pair count for the infinite range. If n > 0 and

    10ⁿ J(n) ≤ 11 H(n)²,

then H(n) ≥ 10ⁿ / 10¹²¹. The constant is deliberately loose. Neither a positive density hypothesis nor bounds at adjacent scales are required.

Choose m with 10ᵐ ≤ J(n) < 10ᵐ⁺¹. The seed supplies the pair (1,8). When m ≤ n, combine the two-level estimate above with A(j+1) ≤ A(j) + 9(H(j)+1). They give H(n) ≤ 30 · (31/10)ⁿ⁻ᵐ · 10ᵐ. Squaring and using the displayed bound would give 1000ʳ ≤ 9900 · 961ʳ for r = n−m. Thus r < 240. When J(n) is already larger than the cutoff the conclusion follows directly.

The [displacement audit](AuditDisplacement.lean) and [growth audit](AuditTenGrowth.lean) check three and five more results respectively. The proof of the near-pair inequality alone does not establish that the required cutoffs occur.

## A single criterion with no growth assumption

[TenCriterion.lean](TenCriterion.lean) proves that the original permutation statement is equivalent to the following one condition on the attained values. For every positive integer L there are arbitrarily large n with

    L · 10ⁿ J(n) ≤ (10L+1) H(n)².

Equivalently, the lower limit of 10ⁿ J(n) / H(n)² is at most 10. The right endpoint of a pair need not be below 10ⁿ. Both endpoints must occur somewhere on the actual infinite trajectory. The coefficient is sharp for a permutation, since then H(n) = 10ⁿ−1 and J(n) = 10 H(n). This does not establish the condition.

The single-scale sparse estimate forces H(n) ≥ 10ⁿ / 10¹²¹ at any such cutoff with L ≥ 1 and n > 0. The displacement theorem gives 10 H(n) − J(n) = o(10ⁿ) without a density assumption. If m never appears, all sufficiently large scales have a positive fraction missing by the [decimal cone obstruction](../TermDensityDichotomy.lean). This makes the normalized pair count eventually larger than 10 by a fixed positive margin, a contradiction.

## A quantitative boundary estimate

[BoundaryCost.lean](BoundaryCost.lean) applies to **every** stream satisfying the guarded-cut rule from index 12. Let B(n) count post-seed prefixes x below 10ⁿ with x+1 absent from that prefix dictionary. The nonnegative potential G(n) = 153 A(n) + 13 B(n) + 26 satisfies

    G(0) ≤ 192,      G(n+1) + 10 H(n) − J(n) ≤ 10 G(n).

A lost neighbour either crosses a prefix boundary or belongs to a parent with a missing extension. The initial twelve values and the upper endpoint contribute bounded errors. Dividing by 10ⁿ and summing bounds the total normalized deficit by 1920.

The [correlation audit](AuditTenCriterion.lean) and [boundary audit](AuditBoundaryCost.lean) record the theorem checks.

## An explicit bound and a finite certificate

Call a scale n light at precision k when n ≥ k+2 and

    10ᵏ · 10ⁿ · J(n) ≤ (10 · 10ᵏ + 1) H(n)².

If m > 0 is absent and 10m+9 < 10ᵏ, [LimitedWindows.lean](LimitedWindows.lean) bounds the sum of H(n)/10ⁿ over any finite set of light scales by 1920 · 10ᵏ. The bound holds for streams satisfying the guarded rule from index 12. For A301743 the single-scale sparse estimate also bounds the number of such scales by 1920 · 10ᵏ · 10¹²¹.

[PairInventory.lean](PairInventory.lean) passes the weighted inequality to **one finite inventory**. Fix M ≥ 13 and compute both endpoints of every pair using only the first M terms. If a finite set of light scales has total weight strictly greater than 1920 · 10ᵏ, every positive m with 10m+9 < 10ᵏ is already among those M terms. Conversely, existence of these finite certificates for every k is equivalent to the original conjecture.

The extension used in the proof repeats the last observed value. Its range equals the finite inventory, and every legal guarded predecessor is still earlier. The proof never applies the infinite adjacent-sum equation or injectivity to that extension. This certificate is an existence criterion with a large threshold. It has not been obtained at arbitrary widths.

See the [scale audit](AuditLimitedWindows.lean) and [inventory audit](AuditPairInventory.lean).

## Unconditional bound for reciprocal losses

For any finite set of positive attained values x that fail to start a run of h+1 consecutive attained values, the sum of 1/x over the set is at most 19200 h². [HarmonicBoundary.lean](HarmonicBoundary.lean) proves this uniformly for every stream guarded from index 12, without assuming positive density or divergence of the whole reciprocal sum. Charge the first missing successor to a one-step boundary, and bound the latter by the summable decimal-scale deficits. See the [axiom report declarations](AuditHarmonicBoundary.lean).

## Keeping the initial seed in a test of the guard

[NineCounter.lean](NineCounter.lean) constructs a positive injective stream with the same first twelve terms as A301743. After the seed take, in increasing order and skipping terms already used, positive multiples of ten with no adjacent nonzero digits. Every guarded prefix appears earlier, but the stream misses 5. This checks the limits of the guarded rule alone. It does not refute the OEIS conjecture. See [the audit](AuditNineCounter.lean).

## Two complementary short-pair estimates

[DirectPairs.lean](DirectPairs.lean) targets the complete permutation statement. Let B count ordered pairs with positive difference from 1 through 9 and C those with difference exactly 10. Use the same cutoff for the smaller endpoint as above. An eventual upper limit at most 9 for 10ⁿ B / H(n)² and a lower limit at most 1 for 10ⁿ C / H(n)² suffice. Indeed these give the combined estimate at arbitrarily late common cutoffs. Both numerical hypotheses remain open.

The [formal statement by Sudharsan Rajendiran](https://github.com/lefttosolve2/open-math-agents/blob/5b4d50160b318e22fd60dfdd5b76787d2473aa62/statements/oeis-a301743.lean) is expanded literally at the final target in the local file. The Left to Solve submission uses its required type reference. Validity is from [@qxy2003](https://github.com/lefttosolve2/open-math-agents/pull/173010). The seed and guard adapt [PR 400065](https://github.com/lefttosolve2/open-math-agents/pull/400065) after [@bjquinn, PR 385781](https://github.com/lefttosolve2/open-math-agents/pull/385781), @brennanmceachran and @qxy2003. The right-deficit count follows [StuckTransfer](../StuckTransfer.lean) by Liuning Peng with Antigravity. See [the standalone audit](AuditDirectPairs.lean).

## Summable discrepancy, including the zero-density case

[PairError.lean](PairError.lean) proves the following unconditionally for A301743. For n ≥ 1 put X = 10ⁿ. The excess

    10 H(n)² / (X J(n)) − H(n)/X

is nonnegative, and all finite initial sums are at most 600,000,000. The large constant serves only as a uniform bound. The seed guarantees that J(n) is nonzero. In particular the inverse pair statistic tracks the actual decimal density even along extremely sparse scales.

When H(n) ≤ 13 J(n), the discrepancy is charged directly to the short-pair deficit. Otherwise take the earliest width m at which the prefix count reaches J(n). At that width the prefix count is at most 10 J(n), and either missing neighbours or missing right extensions pay for it. Propagating the two growth bounds from m to n introduces the summable factor (961/1000)ⁿ⁻ᵐ after squaring and normalizing. See [the audit](AuditPairError.lean).

[NineGrowth.lean](NineGrowth.lean) finishes the sharpness test for the guarded class. In the exact-seed example, at most 216 pairs have differences 1 through 9. Across four extra digits the auxiliary sparse dictionary grows by a factor of at least 109. Hence even the normalized short-pair count for these nine distances can be arbitrarily small at arbitrarily late cutoffs while 5 is omitted. The tenth distance cannot be dropped in a theorem using the common seed and the guarded rule alone. See [the growth audit](AuditNineGrowth.lean).

## A limit theorem without growth hypotheses

[PairLimit.lean](PairLimit.lean) proves that a single number δ in [0,1] is simultaneously the limit of A(n)/10ⁿ, H(n)/10ⁿ and 10 H(n)²/(10ⁿ J(n)). The latter two sequences differ by an absolutely summable error. If δ > 0 then the normalized pair count 10ⁿ J(n)/H(n)² tends to 10/δ. If δ = 0 then it tends to positive infinity.

These are limits at decimal cutoffs. No convergence at every integer cutoff is presumed. The proof identifies δ as the infimum of the prefix densities. One has δ = 1 exactly when the original permutation conjecture holds. The [audit](AuditPairLimit.lean) checks these implications. The value of δ for A301743 is still undetermined.

## Reciprocal mass on each decimal scale

[HarmonicShell.lean](HarmonicShell.lean) proves that the sum of 1/x over attained values in [10ⁿ,10ⁿ⁺¹) converges as n tends to infinity. Its limit equals the infimum of the analogous shell sums over the post-seed prefix dictionary. The cumulative sum over all attained positive x below 10ᴺ, divided by N, has the same limit. These statements do not assume a lower bound on the number of hits.

For each prefix p, the ten possible children have total reciprocal weight at most 1/p. This makes the prefix shell masses nonincreasing. Seed exceptions and losses charged to missing children change the mass by a summable error. See [the audit](AuditHarmonicShell.lean) and the [earlier harmonic estimates](../../2026-12-30/a301743/HarmonicLogDensity.lean) by Liuning Peng with Antigravity.
