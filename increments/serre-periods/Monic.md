# Modular polynomials and the rational CM list

[BoundedInput.lean](wang/SerreUniformity/BoundedInput.lean) connects the general monic modular polynomial product and the normalized integral numerator proved by Frankie Wang to the Serre uniformity reduction. The signature of the remaining integer input is in [PrimeFormBound.lean](combined/SerreUniformity/PrimeFormBound.lean).

## The two remaining inputs

* Geometric uniformity in the form in [Sernau's rewrite](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Theorems/SerreUniformity.lean) of the work of Alpöge, Anonymous and Claude. Our implication allows any common threshold.
* For each prime $d>324$ congruent to three modulo eight there are two different reduced integer triples of discriminant $-d$. This is the needed consequence of class number one classification. See [Wang's classification](https://github.com/WangFrankie/BakerHeegnerStark/blob/a5e0361558db4d74736ca5965c1d8836eb62705e/BakerHeegnerStark/ClassNumberOne/Classification.lean) and [the reduced form count](https://github.com/WangFrankie/QuadraticNumberFields/blob/a458ae67e9a10e91355afaebfdd55ecbceebc4bc/FormClassGroup/ClassGroup/ClassNumber.lean).

In particular, `rational_cm_of_two_forms` takes just the second input. It gives the one direction of the list classification needed by the problem. No converse or threshold 37 is claimed.

## Proof structure

1. Normalize the periods of a CM curve, recover its invariant and extract a primitive quadratic equation in the fundamental domain. See [CMReduction](SerreUniformity/CMReduction.lean).
2. Specialize the monic modular equation. The division branch and the nonsquare diagonal give [integrality](SerreUniformity/IntegralReduction.lean). The integral expansion of $qj$ and inversion of the variable give [both prime graph identities](Division.md).
3. The identities determine the [specialization above integer j](Graphs.md). Separating integral values in a finite set and using uniqueness of the period lattice forces modular equivalence of all sufficiently large same-discriminant neighbours.
4. Translate modular equivalence into a principal norm representation. The [descent](Descent.md) removes the exceptional primes. The [sieve](Sieve.md) isolates the prime branch. On that branch, the existence of two reduced triples supplies the size bound.
5. [Evaluate the thirteen cases](Thirteen.md), including the two elliptic fixed points and eleven certified approximations. Apply geometric uniformity, using the fact that the torsion and action definitions agree by reduction.

## Source and reproduction

Use a clean checkout of [BakerHeegnerStark at a5e0361](https://github.com/WangFrankie/BakerHeegnerStark/tree/a5e0361558db4d74736ca5965c1d8836eb62705e) by Frankie Wang, copyright 2026, Apache 2.0. From this directory, run `python3 wang/prepare-monic.py /path/to/BakerHeegnerStark /new/output`. Set `WANG_SUBSET` to that new absolute directory. The [file manifest](wang/monic-files.sha256) records the 28 checked external modules in dependency order. Use the Lean 4.36.0 Arithmetic environment with the upstream modules in [CMReduction](SerreUniformity/CMReduction.lean) already available, and keep the sibling numerical directory. Run [replay-monic.sh](replay-monic.sh) for the full local dependency chain.

The external code is based on the Lean 4.35.0 sources. The 4.36.0 adaptation omits an independent level-two example, compares two expansions using the zero modular form, explicitly splits the zero and one coefficient cases of a finite product, and updates the case name for strong induction. The general product theorem and the analytic numerator have their original statements. Full class-number and large-image builds are outside this check.

## Verification status

All 28 external modules in the compatibility subset compiled with Lean 4.36.0 and cached Mathlib dependencies. The preparation script recreated all 28 checked sources and their SHA-256 digests matched the execution host. The local `BoundedInput` module compiled, with only `propext`, `Classical.choice` and `Quot.sound` reported for `graph_equations`, `rational_cm_of_two_forms`, `uniformity_of_prime_bound` and `uniformity_of_geometric_and_forms`. The combined replay script was syntax-checked. The checks were performed incrementally, without a fresh independent rebuild of the whole chain.
