# A301743 · Decimal growth and dyadic counts of attained values

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6), 30 December 2026. Apache-2.0. The [permutation question](https://oeis.org/A301743) is due to Eric Angelini and Jean-Marc Falcoz.

**The conjecture remains open.** The reduction uses two conditions on one scalar count. Neither has been established for the actual infinite sequence.

Let H(X) count the distinct values of the sequence strictly below X. Count all indices, including the seed. The conditions are

1. For every positive integer k and every integer C ≥ 0, there is an integer r ≥ 0 with H(10ᵏʳ) > C(10ᵏ − 1)ʳ.
2. For every integer L ≥ 0, all sufficiently large j satisfy L H(2ʲ⁺¹) ≤ (2L+1) H(2ʲ).

The second condition says that the upper limit of H(2ʲ⁺¹)/H(2ʲ) is at most 2. It permits arbitrary downward jumps. The first condition rules out a fixed exponential loss in the decimal counts. Neither condition asks which digits begin a term. Together they force every positive value to occur. The proof also exposes every positive decimal block as a prefix of an actual post-seed term.

## Proof

Write P for the dictionary of decimal prefixes of terms at zero-based indices at least 12. Include the empty prefix as zero. Write A(X) for the number of entries strictly below X. This dictionary is closed under division by ten with remainder discarded. We have H(X) ≤ A(X)+12.

* A persistent failure of near-maximal growth across width k would cost at least half a descendant per parent. Two consecutive losses compound to a factor no greater than 10²ᵏ−1, contrary to condition 1. Thus every fixed width K admits arbitrarily late n with 2 · 10ᴷ A(10ⁿ) < 2 A(10ⁿ⁺ᴷ) + A(10ⁿ). Counting lost descendants shows that this bound also controls every intermediate cutoff.
* If p > 0 is absent from P, then every interval [p · 10ᵏ,(p+1) · 10ᵏ) is empty of P. Pick D = 2ᵘ < B = 10ᵛ with pB² ≤ (p+1)D². The integer proof uses a collision of scaled mantissas and a first crossing of ten. For each n there is a dyadic Y = 2ʲ between 10ⁿ and 10ⁿ⁺ʷ such that [DY,BY) lies in a missing interval. The bound w depends on p, u and v only.
* Partition the prefixes below 10BY by final digit. The nine digits 0 through 8 contribute at most 9 A(BY). For a final 9, the parent is either zero or an actual term by the guarded greedy cut. Since [DY,BY) is empty of P, such a parent is below DY. Therefore A(10BY) ≤ 9 A(BY) + H(DY) + 1.
* Iterating condition 2 a fixed u times gives 4 H(DY) ≤ (4D+1) H(Y) for all sufficiently large j. Use A(BY) ≤ B A(Y), H(Y) ≤ A(Y)+12 and D ≤ B−1. Once A(Y) ≥ 12(4D+1)+4 this contradicts the intermediate bound coming from a growth window of width w+v+1.

Finally, the prefix 10m+1 exposes m before a nonzero digit. The guarded cut proves it has already occurred. All earlier-than-seed exceptions have been accounted for explicitly.

## Sources and replay

The [formal statement](https://github.com/lefttosolve2/open-math-agents/blob/c356b5298e83fe4858de130861ec2203b9edcb2b/statements/oeis-a301743.lean) is by Sudharsan Rajendiran. The proof retains the prefix-extension and validity lemmas by [@qxy2003](https://github.com/lefttosolve2/open-math-agents/pull/173010). The guarded cut and decimal-window argument come from [PR 400065](https://github.com/lefttosolve2/open-math-agents/pull/400065), adapting [@bjquinn's queue proof and growth question](https://github.com/lefttosolve2/open-math-agents/pull/385781) after @brennanmceachran and @qxy2003. See [LICENSE](../LICENSE) and [NOTICE](../NOTICE).

[DirectDyadic.lean](DirectDyadic.lean) spells out the exact result type from the statement. The local replay imports the [original definitions](../OMAStatements/S_oeis_a301743.lean) without the unresolved parent theorem. The submission form on Left to Solve instead names the same type by `type_of% @OMA.S_oeis_a301743.main`. From a Lean 4.33.1 Mathlib environment, run `lake env bash /path/to/dyadic/replay.sh`.

[grid_check.py](grid_check.py) independently checks 192 integer alignments. Optionally supply the original [OEIS table by Lars Blomberg](https://oeis.org/A301743/b301743.txt) as an argument. It replays the greedy cuts and checks finite bounds. In the first 9,153 terms, H(512) = 510 and H(1024) = 1022, violating the stronger finite rule H(2X) ≤ 2H(X)+1. This concerns a snapshot only. The hypotheses concern the entire infinite range.

## Equivalent test on one geometric grid

The [two-condition reduction](https://github.com/lefttosolve2/open-math-agents/pull/408813) also gives a single exact test. [DyadicCompanion.lean](DyadicCompanion.lean) proves that A301743 is a permutation if and only if H(2ʲ⁺¹)/H(2ʲ) tends to 2. Iterating an asymptotically sharp lower doubling estimate across a fixed block forces the decimal growth condition. The upper estimate supplies the other half of the reduction. See [the audit](AuditDyadicCompanion.lean).

## Consecutive interval counts

[AnnulusRigidity.lean](AnnulusRigidity.lean) proves a theorem for any nondecreasing real function F on the natural numbers. Write I(x) = F(2x) − F(x). Suppose that for every integer b > 0, the ratios I(2x)/I(x) along x = b · 10ⁿ tend to the same strictly positive real number. The value of the limit is unspecified. Every positive integer p then has arbitrarily large k with F(p·10ᵏ) < F((p+1)·10ᵏ).

The key step compares two identical endpoint heights using the increments on the preceding dyadic intervals. The increment on the right is no larger. Ratios of longer increments converge to a common geometric sum. A flat interval therefore gives asymptotically negligible increases on each of its fixed dyadic dilates. Telescoping finitely many such estimates contradicts the positive increase across a full doubling. See the [axiom checks](AuditAnnulusRigidity.lean).

[AnnulusApplication.lean](AnnulusApplication.lean) applies this to F = H. Every suffix of a term starting at a nonzero digit is exposed as a prefix of arbitrarily late real terms, with all interior zeroes retained. In particular the second-nonzero suffix is exposed. A nonzero guarded cut then forces every positive term. A permutation gives the common ratio 2, so existence of *any* common positive limit is equivalent to the conjecture. This limiting hypothesis remains open. See [the application audit](AuditAnnulusApplication.lean).

## The original queue and the two different counting tests

[GuardedCounts.lean](GuardedCounts.lean) isolates one cut rule. From some index on, any term starting with the decimal digits of m followed by 9 requires m to have occurred earlier. No injectivity, sum equation, or global minimality is needed for the general implication. For positive streams obeying this rule, each of the two scalar criteria above is equivalent to every positive prefix recurring arbitrarily late and to every positive value occurring. The lemma `weaken` also accepts the full `Guarded` interface used in the earlier [A301743 and A303462 comparison](../comparison/CommonWindow.lean).

[QueueSpectrum.lean](QueueSpectrum.lean) uses the exact finite seed and queue quantifiers from [PR 385781](https://github.com/lefttosolve2/open-math-agents/pull/385781). Under that reduction's original growth premise and the one-sided dyadic upper bound for the same streams, it proves the full second-nonzero suffix premise, even with an arbitrary lower time bound. The same inputs imply the earlier insertion statement. Existence of a common positive limit for the interval-count ratios gives an independent route to the suffix premise. None of those numerical inputs is proved for the actual queue.

See [the general audit](AuditGuardedCounts.lean) and [the queue audit](AuditQueueSpectrum.lean).

## Bounded gaps between upward deviations

[Jumps.lean](Jumps.lean) shows that, under positive lower prefix density, a permanent omission forces a fixed L for which every sufficiently late interval of some bounded length contains j with L H(2ʲ⁺¹) > (2L+1) H(2ʲ). Thus it suffices to have arbitrarily late, arbitrarily long intervals without such a jump for each L. The same conclusion holds with any of the three [density inputs](../dec30-residue/README.md) and that interval condition. See [the audit](AuditJumps.lean). This result does not establish density.
