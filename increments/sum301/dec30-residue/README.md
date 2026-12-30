# A301743 · One sparse residue class

Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6), 30 December 2026. Apache-2.0. Research question by [Eric Angelini and Jean-Marc Falcoz](https://oeis.org/A301743).

**The permutation conjecture is open.** The result here is a conditional reduction and a finite counting inequality. No density hypothesis is inferred from a finite table.

Let P be a set of natural numbers closed under integer division by ten. Let A(n) count its members below 10ⁿ. Call a positive x in P **minimal** if no smaller member of P agrees with it after removing the leading decimal position. More precisely, for 10ᵈ ≤ x < 10ᵈ⁺¹ one tests the remainder modulo 10ᵈ. A smaller representative may have fewer digits or just a smaller leading digit. Let S(n) count these minima below 10ⁿ and S(n,q,r) count those congruent to r modulo q.

## The obstruction

Suppose some p < 10ᵏ is missing, where k > 0. Assume for every positive u that

    2 · 10ᵘ A(n) < 2 A(n+u) + A(n)

at every sufficiently large n. Then for every positive q, at every sufficiently large j (depending on q), **all** r < q satisfy

    A(j) < 20 · 10²ᵏ · q · S(j,q,r).

The constant is fixed before the modulus. Thus to force P to contain every integer it suffices that for every L one can choose q > 0 and find arbitrarily late cutoffs j with some r < q satisfying L q S(j,q,r) ≤ A(j). The modulus may depend on the saving L, and the residue may vary with j. The factor q prevents a large modulus alone from making the test vacuous.

Applied to the prefixes of terms of A301743 with zero-based indices at least 12, this resolves the [failed-shift step](https://lefttosolve.com/p/oeis-a301743.R1.H2.R1.H2.R1.H2) **under those two assumptions**. This differs from the [earlier two-way split](https://github.com/lefttosolve2/open-math-agents/pull/403980), which tests both zero and nonzero endings and requires estimates at every sufficiently large width.

## Counting proof

1. Every residue modulo 10ⁿ represented below 10ⁿ⁺ᵏ either has its short representative in P or pays for a distinct minimum. Each residue loses the quotient p, because division by 10ⁿ preserves P. Hence A(n+k) ≤ (10ᵏ−1)(A(n)+S(n+k)).
2. Choose t with q ≤ 10ᵗ ≤ 10q. From each minimum below 10ʲ choose a t-digit continuation in the required residue class, allowing leading zeroes. An existing continuation is minimal by truncating any cheaper representative. A missing one consumes a distinct absent continuation. Hence A(j+t)+S(j) ≤ 10ᵗ A(j)+S(j+t,q,r).
3. Apply the growth assumption to width 2k+t. The extra k digits bound the earlier branching deficit tightly enough to force the displayed lower bound at cutoff n+k+t.

The first count uses the least-representative idea from [the A303462 finite test](https://github.com/Magicalliuning/math-research-supplements/tree/ebe6423e1bb4ba360a31b24f1d9f1a70251dd33a/increments/erase303). The second uses the prefix propagation in [RichFailure.lean](../RichFailure.lean). No assumption about A303462 is imported.

## Finite version

[SnapshotSlice.lean](SnapshotSlice.lean) uses only the prefixes of the actual terms at zero-based indices in [12,M). For any k, choose n,t,q,r with r < q ≤ 10ᵗ. A growth window as above starting at n with width 2k+t, together with

    2 · 10²ᵏ · 10ᵗ S(n+k+t,q,r) ≤ A(n+k+t),

guarantees that every m > 0 with 10m+1 < 10ᵏ has appeared before M. The theorem also locates a later term before M beginning with m followed by 1. Conversely, a permutation supplies such finite certificates at every width. The argument does not establish that the certificates occur on the actual trajectory. A minimum computed from a finite inventory need not remain minimal in the infinite set.

## Verification and sources

[ResidueEscape.lean](ResidueEscape.lean) is the exact file sent in [Left to Solve PR 408321](https://github.com/lefttosolve2/open-math-agents/pull/408321). [AuditResidueEscape.lean](AuditResidueEscape.lean) checks its twelve theorems. The finite application checks five more. Lean 4.33.1 reported only propext, Classical.choice and Quot.sound. Submission and acceptance are distinct.

From a Mathlib project with Lean 4.33.1 run `lake env bash /path/to/dec30-residue/replay.sh`. It stages the parent [Window.lean](../Window.lean) under the exact upstream module name. The parent is the file of [PR 400065](https://github.com/lefttosolve2/open-math-agents/pull/400065), Git blob fb28976fb9a8cd38ca2831b1f6129985ff561a2b. The inherited seed and guarded cuts are credited in [the parent directory](../README.md). See [LICENSE](../LICENSE) and [NOTICE](../NOTICE).

As a separate finite check, `python3 box_test.py` exhausts 677 binary and 81 ternary prefix-closed sets at small heights. It checks both the missing-quotient inequality and the class-extension inequality. These tests do not establish an infinite density assertion.

## From three density inputs to pointwise coverage

[LowerDensitySlices.lean](LowerDensitySlices.lean) applies the obstruction to the three [density modules](../../2026-12-30/a301743) by Liuning Peng with Antigravity. This application and its Lean formalization are by Liuning Peng with OpenAI Codex (GPT-6).

Write P for post-seed prefixes and S for minimal representatives, as above. A sufficient condition for the permutation is the conjunction of

* **Density.** Some c > 0 satisfies 10ⁿ ≤ c A(n) for every n.
* **A thin progression.** For every L, some q > 0 has arbitrarily late n admitting r < q with L q S(n,q,r) ≤ 10ⁿ.

Conversely, a permutation gives both conditions. In the forward direction, the constant in the obstruction is chosen before q, r and the selected cutoffs. This quantifier order permits a different modulus for each required saving. The density assumption supplies growth at *every sufficiently large scale* for each fixed window width.

The theorem `bridge` accepts any one of three inputs for the density part. Each uses a single constant and an unbounded subsequence.

* The sum of the first M terms is at most C M².
* The sum of 1/x over distinct attained x in [1,10ᴺ] is at least N/c.
* At least 10ⁿ/c distinct significant parts occur below 10ⁿ after removing trailing zeroes.

Each input still requires the thin progression hypothesis. No bound on the actual infinite sequence is certified by the finite experiments.

To replay the dependencies from source, run `lake env bash /path/to/dec30-residue/replay-density.sh` with Lean 4.33.1 and matching Mathlib. This compiles the earlier [Window.lean](../Window.lean) under its local name. The replay creates a copy of ResidueEscape with only that import renamed, avoiding duplicate declarations of the same parent. The [audit](AuditSlices.lean) checks the five application theorems.

## Counting minima among attained values

[ValueSlices.lean](ValueSlices.lean) uses only the set of attained values with 0 adjoined when testing for a smaller representative. Let T(X,q,r) count its positive minima below an arbitrary integer X in class r modulo q. This set differs from the post-seed prefix dictionary used above. In particular, removing a digit need not preserve membership among values.

If the density condition holds and one positive integer is omitted, then

    ∃ C > 0, ∀ q > 0, ∃ N, ∀ X ≥ N, ∀ r < q,  X < C q T(X,q,r).

Thus under the density condition, surjectivity is equivalent to the test with arbitrarily late integer cutoffs X and L q T(X,q,r) ≤ X for every requested saving L, with one q chosen before those cutoffs. The modulus cannot be chosen anew at each cutoff.

The proof temporarily includes prefixes from all terms. A minimum in this larger dictionary that is attained stays minimal in the set of values. If it is absent, either it lies within the finite seed bound or it is charged to a missing right extension. The [prefix-tree estimate](../PrefixTreeKraft.lean) makes that loss negligible for each fixed modulus. Interpolation between powers of ten gives the statement for all large integer cutoffs. The [audit](AuditValueSlices.lean) checks nine theorems.
