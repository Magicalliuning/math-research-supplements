# A301743 · Decimal cuts, recurrence and growth

Liuning Peng (@Magicalliuning), 29 December 2026. Developed and formalized with OpenAI Codex (GPT-6). Apache-2.0.

**The permutation conjecture remains open.** For the [Angelini–Falcoz sequence](https://oeis.org/A301743), the following results have Lean 4.33.1 proofs. A conditional implication has all its premises in the theorem signature.

| Result | Lean statement | Scope |
| --- | --- | --- |
| One fixed nonzero digit d occurs in arbitrarily late pairs a(j) = 10ᵗ (10 a(i) + d) with i < j | [greedy_fixed_digit](ReturnActual.lean) | Unconditional for the actual greedy sequence |
| Removing all trailing zeroes leaves an unbounded set of values | [unbounded_parts](Significant.lean) | Every valid stream |
| Every listed terminal alphabet is escaped arbitrarily late | [leave_row](RankCases.lean) | Ten checked carry-rank assignments |
| More than n/128 positions share a trailing-zero count within the same prefix, for arbitrarily large n | [repeated_frequency](Frequency.lean) | Unconditional |
| Two arbitrarily late terms have equal trailing-zero counts | [greedy_collisions](ZeroActual.lean) | Unconditional |
| No eventually constant nonzero residue modulo any power of ten | [greedy_residue](EndActual.lean) | Unconditional |
| No permanent Fibonacci continuation | [actual_no_tail](ResultTail.lean) | Actual sequence and queue law |
| Equal six-digit heads, parities and least unused value can give different choices | [no_summary](Collision.lean) | Kernel-checked real cuts after 548 and 606 terms |
| Exact insertion at the least gap and uniform pre-decision visibility | [least_gap and uniform](Lookahead.lean) | Unconditional |
| Guarded-window inventory across A301743 and A303462 | [coincide](comparison/CommonWindow.lean) | Exact intersection and finite bounds |
| Complete families of failed descents in each arithmetic progression | [progression_trees](ArithmeticTrees.lean) | Under full growth and one permanent omission |
| Single-width finite certificates characterize the conjecture | [permutation_iff](Finite.lean) | Equivalence |
| Ordinary prefixes and attained values have equivalent power-scale growth | [queue_growth_iff](Actual.lean) | Equivalence |
| Raw disjunctivity is equivalent to arbitrarily late terms in every terminal residue class | [words_iff_endings](WordsResidues.lean) | Exact equivalence |
| One terminal class permits strict descent while preserving the other digits | [descent_test](Narrow.lean) | Equivalent when the raw stream is disjunctive |
| One residue class separates a family from its failed shifts | [local_test](LocalTest.lean) | Exact equivalence, no growth assumption |
| Failed shifts must have full growth under a permanent omission and full growth of the family | [permutation_test](Dichotomy.lean) | Exact equivalence |
| Vanishing terminal residues force subpolynomial range counts, superpolynomial digit length, forbidden close zero blocks, and zero nonzero-digit density | [subpower_of_vanishes, superpoly_digit_length, no_close_zero_block, nz_density_zero](ZeroSparse.lean) | Conditional on `Guarded` and `Vanishes` (and `Valid` for length/density) |
| Under full growth, every residue class mod 10ᵏ crosses both below and above 1/10ᵏ arbitrarily late, and every class mod any q > 0 recurs arbitrarily late | [full_growth_limsup_residue, full_growth_liminf_residue, full_growth_to_all_mod](MissingEnding.lean) | Conditional on `Guarded` and `FullGrowth` |
| For the actual greedy sequence, full growth implies disjunctivity (and `Loss` in every terminal class under a permanent omission) | [greedy_full_growth_to_disjunctive, greedy_full_growth_failure_everywhere](MissingEnding.lean) | Conditional on `FullGrowth` |
| Complete intervals retain the growth condition | [queue_complete_iff](IntervalActual.lean) | Equivalence at every fixed depth |
| Disjunctivity of the raw stream and exact shift closure for one ending imply insertion | [Marker](Marker.lean) | Both conditions remain open |
| Three finite sample estimates imply the exact permutation statement | [three_estimates](Combined.lean) | All three estimates remain open |

The integrated route uses [small significant parts and rare long zero runs](Parts.lean) to obtain the growth input of [PR 385781](https://github.com/lefttosolve2/open-math-agents/pull/385781). That input yields [right branching](Growth.lean), so the only additional premise needed for [suffix exposure](Shift.lean) is the comparison of right and left deficits. [Bridge.lean](Bridge.lean) then gives surjectivity. The direct estimate in [Window.lean](Window.lean) is a separate route. Scope, attributions and proof details follow below.

**Reproduction.** From a Mathlib project with Lean 4.33.1 run `lake env bash /path/to/sum301/replay.sh`. The script builds all local modules into a fresh temporary directory. Only propext, Classical.choice and Quot.sound occur in the axiom reports. GitHub publication and acceptance by Left to Solve are separate.

## A quantitative obstruction to an omitted integer

**Conditional reduction.** For the [Angelini–Falcoz conjecture](https://oeis.org/A301743), [Window.lean](Window.lean) proves the [remaining insertion step](https://lefttosolve.com/p/oeis-a301743.R1.H2.R1.H2) from two growth and recurrence conditions. Both conditions remain open. The argument allows infinitely many failed shifts.

Let P contain the distinct decimal prefixes of terms with zero-based index at least 12. Include the empty prefix as 0. Write A(n) for the number of members below 10ⁿ and B(n) for the number among them that leave P when their leading digit and any subsequent leading zeroes are removed. The use of the entire sequence matters. A finite prefix cannot certify a permanent failure.

* H1 asks that for every positive width k, arbitrarily late n satisfy 2 A(n+k) > (2·10ᵏ − 1) A(n).
* H2 asks that B(n)/A(n) tend to zero.

### What the proof counts

Suppose the leading block p below 10ᵏ is absent at a cut of width n, meaning that no x in P has floor(x/10ⁿ) = p. The general lemma `missing_block` gives

    A(n+k) ≤ (10ᵏ − 1) A(n) + k·10ᵏ B(n+k).

If the remainder belongs to P, store the quotient and the remainder. Otherwise pad x to n+k digits and remove digits from the left until membership first fails. Store the preceding member, the position and the removed digits. This encodes x even when a cut passes through zeroes. On every H1 window with the block absent, the ratio B(n+k)/A(n+k) exceeds 1/((2·10ᵏ+1)k·10ᵏ). Thus H2 forces each positive block to appear at arbitrarily large cuts.

For a missing m, apply this to p = 10m+1. A real term then begins with m followed immediately by 1. The greedy cut lemma forces m to have occurred earlier. Taking the actual sequence itself supplies the infinite witness. The extra digit is essential because a cut before zero can be inadmissible.

### Sources and verification

The guarded cut proof is adapted from [@bjquinn, PR 385781](https://github.com/lefttosolve2/open-math-agents/pull/385781), crediting @brennanmceachran and @qxy2003. The counting lemmas and the application to sparse failed shifts are the contribution here. The earlier reduction requires the full suffix at every second nonzero digit to reappear as a prefix. Here only the asymptotic proportion of failures among distinct prefixes enters the argument.

The supplied dependencies are extracts of [Left to Solve at 8801a801](https://github.com/lefttosolve2/open-math-agents/tree/8801a801e62d83169d87051b9b64e03da7dc8434). The statement by Sudharsan Rajendiran is retained through the definitions. The first reduction by @qxy2003 is retained through its hypotheses, and the step by @Viking78Bot is included. This omits the open parent declaration and all uses of it. See LICENSE and NOTICE.

[Audit.lean](Audit.lean) checks the five theorems in the direct estimate.

## A finite certificate at a single width

[Transfer.lean](Transfer.lean) proves a counting bound in any base b > 1. Consider a finite set S of n-digit words, allowing left padding with zeroes. The reverse de Bruijn transition prepends d and deletes the last digit. Suppose each word outside an exceptional set B admits all b transitions within S. For a prescribed k-digit prefix p, with k ≤ n, let C(p) count its occurrences at the start of words of S. Then

    (b−1)|S| + |B| ≤ bᵏ ((b−1) C(p) + |B|).

Indeed, prepend the leading digit of p to each word beginning with the remaining k−1 digits. Each output has at most b preimages. Removing up to |B| exceptions gives the one-step estimate, which iterates. This uses no distribution hypothesis on words at other widths.

[Finite.lean](Finite.lean) applies the bound in base ten. Each stored integer must be witnessed, **without padding**, as a prefix of a real term at an index in [12,N). If

    (10ᵏ−1)|B| < 9|S|,

then every positive m with 10m+1 < 10ᵏ occurs before N. The proof also locates a later exposing term before N. The set S may be a subset of the observed dictionary. Theorem `Sum301.permutation_iff` proves that the original conjecture is equivalent to the existence of such a finite certificate for every k. In the reverse direction, surjectivity supplies a whole finite dictionary by taking large multiples of powers of ten. Existence for unbounded k remains open.

The replay now includes six more axiom checks in [AuditFinite.lean](AuditFinite.lean). The graph operation is standard. The theorem here gives the explicit bound and its application to the actual greedy sequence.

## Application to the suffix exposure target

[Shift.lean](Shift.lean) applies the finite bound directly to [R1.H2.R2.H2](https://lefttosolve.com/p/oeis-a301743.R1.H2.R2.H2). This is a second conditional reduction. Its two hypotheses refer to finite samples of the queue law from [PR 385781](https://github.com/lefttosolve2/open-math-agents/pull/385781). Both are open.

For a width n and cutoff N, let S consist of the integers below 10ⁿ whose decimal digits are prefixes of terms with indices in [12,N). The empty word is included when the sample is nonempty. Write R for the members x for which some 10x+d is missing from the full sample dictionary. Write B for the members for which some prepend-and-drop transition leaves S.

1. For every L and minimum width K, some n ≥ K and N satisfy L (|R|+1) < |S|.
2. There is a constant c such that for each n and N, some M ≥ N at the same width has |B at M| ≤ c (|R at N|+1).

For a k-digit suffix, choose L = 10ᵏ c and K = k. Prefix counts cannot decrease when M replaces N. The two inequalities give a finite certificate at M, so the desired suffix occurs as an actual prefix. No control of its following digit is needed. The conclusion requires an index at least 12, with no ordering relative to the original term.

The checked submission imports the original upstream module. The standalone replay also includes that module for the integrated result below. The module repeats the three counting lemmas from Transfer in the required submission namespace. [AuditShift.lean](AuditShift.lean) checks those and the reduction.

## One growth assumption suffices for both routes

[Growth.lean](Growth.lean) proves `growth_to_branching` for **any sequence**, with any fixed number r of initial entries discarded. The power-scale growth condition from [PR 385781](https://github.com/lefttosolve2/open-math-agents/pull/385781) already implies the finite right-branching hypothesis in Shift. No greedy or queue assumptions are needed for this implication.

For a finite prefix dictionary, let A(n) count its entries below 10ⁿ and R(n) those entries missing a right extension. Each incomplete entry accounts for at least one distinct absent child, hence A(n+1)+R(n) ≤ 10 A(n). Suppose A(n) ≤ L(R(n)+1) at every sufficiently large width and every sample time. Choose h beyond that threshold with 10ʰ ≥ (L+1)(r+1), and set b = 10ʰ⁺¹. The block estimate gives

    A((h+1)j) + r ≤ (b−1)ʲ     for every positive j.

The bound holds uniformly over all finite sample times. Choose one sample capturing every attained value below bʲ after the initial r entries. Even adding those r entries cannot beat the power-scale bound. This contradicts the growth hypothesis.

[Bridge.lean](Bridge.lean) instantiates the implication and derives the original permutation statement in `Sum301.combined`. **Two inputs remain unproved** — the upstream power-scale growth hypothesis and the finite comparison of left and right deficits. The finite right-branching premise adds no third assumption. The application uses the actual upstream theorem, so the replay includes the complete [R2 dependency by @bjquinn](https://github.com/lefttosolve2/open-math-agents/blob/8801a801e62d83169d87051b9b64e03da7dc8434/reductions/oeis-a301743.R1.H2.R2.lean), Git blob 44c6e17a8a60342f0d3c887a9f050629112af5de, under its original license. [AuditBridge.lean](AuditBridge.lean) checks all nine results in these two modules.

## The growth condition is invariant under passing to ordinary prefixes

[Actual.lean](Actual.lean) proves this equivalence for both the lexicographic sequence and the original finite queue law. In particular `Sum301.queue_growth_iff` has exactly the upstream R2.H1 on the left. On the right we count distinct prefixes of terms at indices at least 12. These are ordinary prefixes, including cuts before zero, even when the containing term is arbitrarily large.

Let T(X) count attained positive values below X and P(X) count those distinct prefixes below X, including the empty word. For X ≤ 10ⁿ, [PrefixGrowth.lean](PrefixGrowth.lean) gives

    P(X) ≤ 1 + 9 n (T(X) + 1).

To decode a nonempty prefix, remove its trailing zeroes and its last nonzero digit. What remains is empty or an actual earlier term, since that cut precedes a nonzero digit. Store the remaining number, the deleted digit and the zero count. In the reverse comparison only the twelve initial entries can be lost.

[Absorb.lean](Absorb.lean) proves the general transfer principle needed for the quantifiers. If, for every integer b > 1, the number of elements below bᵏ exceeds (b−1)ᵏ for some k, that property passes across a covering estimate with a fixed multiple of bk as overhead. The proof enlarges b to a fixed power before invoking the hypothesis. It works with natural numbers and finite sets. These equivalences leave the growth assertion open. See [AuditActual.lean](AuditActual.lean) for the eleven axiom checks.

## Unconditional result · no permanent Fibonacci continuation

For every starting index N there is i ≥ N with a(i+2) ≠ a(i) + a(i+1). [ResultTail.lean](ResultTail.lean) proves this directly for the lexicographically earliest sequence, and separately for the finite queue law. In the queue version it also proves that infinitely many cuts leave a nonempty word beginning with a nonzero digit. This does not ensure a return to any prescribed prefix.

The proof in [NoTail.lean](NoTail.lean) needs only positivity and the guarded cut property. Suppose a Fibonacci tail starts. Once past a finite warmup and above the seed maximum, integer division by ten places each term strictly between the terms five and four positions earlier. A nonzero units digit would force exactly this intervening integer to have occurred. All sufficiently late terms are therefore divisible by ten. The recurrence propagates divisibility backwards along the tail.

Suppose now that all tail terms are divisible by 10ᵗ for t ≥ 1. Divide by this power. If a sufficiently late quotient has nonzero units, cutting just before that digit in the original term forces the quotient with its final digit deleted to be another original tail term. Its own units digit vanishes. Thus in the normalized tail, a nonzero units digit forces zero tens. [Residue.lean](Residue.lean) rules this out unless all units vanish eventually. In a Fibonacci recurrence satisfying this restriction, starting at a nonzero units digit forces the residue modulo 100 to increase strictly every four steps. This cannot persist. Pulling divisibility back again gives divisibility of a fixed positive integer by arbitrarily large powers of ten.

This excludes the infinite use of a valid continuation mechanism from [PR 385781](https://github.com/lefttosolve2/open-math-agents/pull/385781) by the actual greedy stream. A Fibonacci continuation remains valid as an alternative witness. [AuditTail.lean](AuditTail.lean) checks the eleven results.

## Unconditional result · unbounded values after stripping trailing zeroes

[Significant.lean](Significant.lean) proves that every valid sequence has arbitrarily late terms whose values, even after removing all final zeroes, exceed any given bound. This applies to any positive injective sequence satisfying the two-stream equation. It rules out generating the sequence by appending zeroes to members of a fixed finite set.

The proof uses [Crossings.lean](Crossings.lean). If every sufficiently late term is divisible by 10ᵏ for each fixed k, then arbitrarily late sum boundaries must occur strictly inside terms. Otherwise late sum boundaries would all coincide with term boundaries. The sum string eventually outpaces the same-index term string in length, so each such alignment ends at a strictly later term. Divisibility by an arbitrary power of ten then pulls back through these alignments to a fixed positive term, which is impossible.

Moreover, at arbitrarily late interior cuts the prefix of the containing term before the cut is a positive multiple of 10ᵏ, for arbitrarily large k. Its next digit is nonzero because a new sum starts there. A bounded family of values after stripping final zeroes would force eventual divisibility by every power, by injectivity. But a prefix before a nonzero digit of such a term cannot be arbitrarily large. See [AuditCore.lean](AuditCore.lean). No density or surjectivity conclusion follows from unboundedness alone.

## Unconditional result · a fixed digit in infinitely many real returns

[ReturnActual.lean](ReturnActual.lean) proves that there is **one digit d in 1 through 9** such that, for every N, there exist indices N ≤ i < j and t ≥ 0 with a(i) > N and

    a(j) = 10ᵗ (10 a(i) + d).

Thus arbitrarily late and arbitrarily large earlier terms reappear at the start of a later term, followed by the same digit d and then only zeroes. The number of zeroes can vary. The proof gives no prescribed digit, and does not claim this for every earlier term.

[Returns.lean](Returns.lean) combines the unbounded significant parts theorem with guarded cuts. Strip the final zeroes from a term with a sufficiently large remaining part. The prefix before its last nonzero digit is larger than every value in a prescribed finite history. It must occur earlier, hence after that history. The finite pigeonhole principle fixes the digit independently of the history. See [AuditReturns.lean](AuditReturns.lean).

## A sufficient pair of finite estimates for R2.H1

[Parts.lean](Parts.lean) proves the following conditional reduction. Fix b > 1. At scale k put Q = bᵏ, R = (b−1)ᵏ, N = Q² and M = floor(Q/R). Sample the distinct values at zero-based indices from 12 through N−1.

* For arbitrarily large k, more than 10 QR sampled values have significant part in [10,N). The significant part is obtained by deleting all final zeroes.
* For all sufficiently large k, at most QR sampled values are divisible by 10ᴹ.

These are open hypotheses for every b. The second one allows exceptions of arbitrary size. Remove its exceptional values at a scale satisfying both conditions. Each survivor is uniquely specified by a parent below N, a digit in 1 through 9, and fewer than M trailing zeroes. The parent really occurred by the greedy cut rule. A cover of the attained values below N with at most R² elements would encode at most 9 MR² ≤ 9 QR survivors, contradicting the first estimate. This proves the upstream growth conclusion at exponent 2k. [AuditParts.lean](AuditParts.lean) checks the two helper lemmas and the reduction.

## What growth alone would imply

[IntervalActual.lean](IntervalActual.lean) proves a strengthening of the **consequences** of the open growth hypothesis. Fix any nonnegative integer k. Consider all positive roots p for which every integer

    10ᵗ p + d,    0 ≤ t ≤ k,    0 ≤ d < 10ᵗ

occurs as a whole term. These include every possible string of up to k digits appended to p, with zeroes allowed anywhere. Full power-scale growth of this set of roots is equivalent to full power-scale growth of the term set. This is proved both for the actual lexicographic stream and for the upstream queue hypothesis R2.H1.

In particular R2.H1 would give arbitrarily distant complete intervals of consecutive attained values of length 10ᵏ. It would not locate an interval containing any prescribed small integer.

The proof uses [Dilution.lean](Dilution.lean) to compare growth bounds at different bases. In a prefix-closed dictionary, a node missing any descendant at a fixed depth loses at least one of the possible words there. [Branches.lean](Branches.lean) shows that if the complete nodes have smaller growth, the entire dictionary has smaller growth as well. [Intervals.lean](Intervals.lean) takes one extra digit of depth and uses the digit 1 to obtain a guarded cut after each prescribed extension. This recovers actual terms, even when the prescribed extension ends in zero. See [AuditIntervals.lean](AuditIntervals.lean).

## One growth test for every intermediate family

Choose any family P containing 0 and all attained terms and contained in the set of their ordinary decimal prefixes. No closure property is required. Write L(P) for its members whose leading-digit deletion, with leading zeroes normalized, falls outside P. Write G(P) when for every b > 1 some power bᵏ has more than (b−1)ᵏ members of P below it.

[Dichotomy.lean](Dichotomy.lean) proves the exact equivalence

    A301743 is a permutation  ⇔  G(P) and not G(L(P)).

This works separately with the term set plus 0, with all prefixes, and with every choice between them. In particular, under growth a single permanent omission forces full growth of the failed shifts as well. Neither side of the equivalence has been established unconditionally.

If m is omitted, appending a 1 and enough zeroes gives a leading block absent from every term, including the initial seed. At any sufficiently large decimal base b the bound in Window therefore loses at least one leading block, with a fixed multiple of the failed shifts as the error. If these failures lacked full growth, [Propagate.lean](Propagate.lean) would bound P at bʲ by (1+Cj)(b−1)ʲ. Full growth beats every such bound by regrouping powers. The converse follows because surjectivity makes P the entire set of natural numbers. See [AuditDichotomy.lean](AuditDichotomy.lean).

## A route with no growth or frequency premise

[Marker.lean](Marker.lean) gives a different conditional reduction of the missing-value step. Its two open conditions are the following.

1. Every finite decimal word occurs somewhere in the raw stream. An occurrence may cross term boundaries. This property is called disjunctivity.
2. There exists one nonempty terminal word w such that whenever a term ends in w and has at least two nonzero digits, the suffix beginning at its second nonzero digit is another whole term. The witness index is unrestricted.

No frequency lower bound is imposed. Only the terms with this ending are tested, but the returned word must be a whole term. This distinction matters when applying the rule repeatedly.

For any target m choose a marker consisting of a long positive run of ones followed by w. Seek the digits of m followed by this marker and one final 1. To get the block inside a single late term, ask for two adjacent copies beyond a long padding. Injectivity ensures that every late term is longer than the two copies together. A boundary cutting the first copy leaves the second copy intact.

Cut before the final 1. The guarded prefix must already be a term, and it ends in w. Repeatedly delete the leading nonzero digit and any zeroes that follow it until the digits of m are exposed. The same terminal word survives each deletion. The marker keeps this term longer than any seed term and supplies a nonzero digit immediately after m. A final guarded cut yields the required occurrence.

The guarded cut argument and first-nonzero split are adapted from [PR 385781](https://github.com/lefttosolve2/open-math-agents/pull/385781). [AuditMarker.lean](AuditMarker.lean) checks the six results.

## A single residue class is enough for an exact test

[LocalTest.lean](LocalTest.lean) allows the same intermediate family P as the growth test. A family meets every refinement of c modulo 10ᵏ if, for each n ≥ k, every r below 10ⁿ congruent to c modulo 10ᵏ is the remainder of at least one member modulo 10ⁿ. This is local density in the decimal congruence topology, with no assumption on sampling frequencies.

The conjecture is equivalent to finding **one** class in which P meets every refinement and the failed shifts L(P) do not. Equivalently, after shrinking that class, P meets every refinement there and no member there fails the one-digit deletion test.

The key observation in [ResidueClasses.lean](ResidueClasses.lean) applies in every base greater than one. If y below bⁿ is missing from P but has a representative in P modulo bⁿ, the **least** such representative must fail a leading-digit shift. Otherwise deleting its first digit would produce a smaller representative. Thus a class with all refinements occupied and no failures is an entire arithmetic progression in P. Such a progression realizes every positive leading block, contradicting the forbidden block forced by even one omitted value in A301743.

The criterion works with the attained terms plus zero or with all their ordinary prefixes. No specific class has been proved to meet these conditions. See [AuditLocal.lean](AuditLocal.lean).

## Raw words and exact terminal residues coincide

[WordsResidues.lean](WordsResidues.lean) proves three equivalent conditions for the actual greedy sequence.

* Every decimal word occurs somewhere in the digit stream, allowing boundary crossings.
* Every residue modulo each power of ten occurs at arbitrarily late term endings.
* In any one chosen family between terms plus zero and all ordinary prefixes, some residue class meets every finer class.

For the first implication, seek a padded double occurrence of a number with the desired residue followed by 1. A whole copy lies inside a late term. The guard yields an actual earlier term with that residue, and a large leading part puts its index beyond any specified cutoff. Conversely a residue class meeting every refinement can encode any word to the left of its fixed ending.

Theorem `failure_everywhere` gives the obstruction if the raw stream is disjunctive but a positive value is omitted. For *every* intermediate family, the failed shifts then include arbitrarily large values in *every* residue class modulo every power of ten. Hence `word_test` allows a finite number of failures on just one class. Neither disjunctivity nor a class with finitely many failures has been established for the actual sequence. See [AuditWords.lean](AuditWords.lean).

## No nonzero eventual terminal residue

For each k and each r with 0 < r < 10ᵏ, arbitrarily late terms have residue **different from r**. Consequently, if the sequence converges in the topology of congruences modulo powers of ten, the only possible limit is zero. [EndActual.lean](EndActual.lean) does not assert convergence or rule out eventual divisibility by any power. It does not show that every nonzero residue occurs.

The argument applies to every valid stream with the guarded cut property after a finite seed. A hypothetical nonzero constant residue fixes a terminal block R = d·10ᵗ, in base B = 10ᵗ⁺¹. Cutting just before d recovers an earlier term. The recovered quotient tends to infinity, so repeated cutting forces every power of B to divide (B−1)a(i)+R eventually, with the threshold initially depending on the power.

At a sufficiently late sum boundary, write the sum string value as S = p + fT where T is the preceding whole-term string value and f is ten to the length of the incomplete prefix p. The aligned case uses p = 0 and f = 1. Each positive p is an earlier term. If it were a late term, the conflicting congruences for R and 2R would imply B divides R. Hence p and f are bounded, and at sufficiently high precision the congruences become the exact identity

    (B−1)S + 2R = f ((B−1)T + R).

This forces B to divide f. The identity then lifts divisibility one power further at a fixed threshold by backward induction. A fixed positive integer cannot be divisible by all these powers.

[BlockArithmetic.lean](BlockArithmetic.lean) handles lengths and divisibility. [EndLifting.lean](EndLifting.lean) and [EndStability.lean](EndStability.lean) handle the two streams and the uniform threshold. [AuditEnds.lean](AuditEnds.lean) checks the sixteen results.

## Pre-decision opportunities and the exact cost of a miss

[BeforeChoice.lean](BeforeChoice.lean) reads only the first n terms and the first n−1 adjacent sums. An opportunity for m means that the sum string equals the term string followed by the digits of m, a nonzero guard, and possibly further digits. Neither the next term nor a hypothetical continuation appears in this test.

At a cut with n ≥ 12, an unused m is either selected or loses to an unused proper prefix of m immediately followed by a nonzero digit. The latter strictly reduces the remaining inventory of such prefixes. Across any finite selection of actual opportunities, as long as m remains missing, their count is at most the initial unused inventory and at most the length of m minus one. For the least missing integer the first such opportunity is decisive.

[Inventory.lean](Inventory.lean) gives the general injective counting argument. [Opportunities.lean](Opportunities.lean) handles guarded windows, including those crossing term boundaries. [AuditInventory.lean](AuditInventory.lean) checks the results. For comparison see the independently developed [A303462 opportunity budgets](https://github.com/Magicalliuning/math-research-supplements/blob/77b683b4f5db9d447655c940e3d90590f1830b53/increments/erase303/Budget.lean).

`prechoice_iff` proves equivalence to arbitrarily late pre-decision opportunities for every m. In the necessity direction, arbitrarily large all-nine values give carries and force the sum lead to infinity. Large attained numbers beginning with m followed by 1 then provide actual windows. The unresolved step in the other direction is to prove recurrence from the dynamics. Knowing that an alternative continuation exists supplies no such recurrence.

## An information check on two trajectories

Run `python3 table_probe.py b301743.txt b303462.txt` with the [A301743](https://oeis.org/A301743/b301743.txt) and [A303462](https://oeis.org/A303462/b303462.txt) tables. The program checks their byte hashes and replays the finite choices. The A301743 replay begins at the twelve-term seed.

| Sequence | Counts already selected | Shared summary | Different next choices |
| --- | --- | --- | --- |
| A301743 | 548 and 606 | Head 407514, both lengths odd, least unused 53 | 407 and 4075 |
| A303462 | 63 and 77 | Odd phase, projected digits 31416, least unused 25 | 43 and 73 |

For A301743 the possible proper cuts within the six visible digits are 40, 407, 4075 and 40751. The first is used at both records. The second is used only at the later record. A cut after 4 would leave a leading zero. The A303462 comparison independently reproduces the pair in [TraceCheck](https://github.com/Magicalliuning/math-research-supplements/blob/95302d4/increments/erase303/TraceCheck.lean).

[ProtocolProbe.lean](ProtocolProbe.lean) takes the two A301743 rows as data. It proves that the shared summary cannot determine the next choice, that the occupancy bit resolves this pair, and that complementing the reported bit preserves OpenAI's [Protocol.charge](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Protocol.lean) for arbitrary input masses while reversing the decision under the unchanged decoder. This is an information diagnostic. No number-field or entropy inequality is applied. The finite table replay is separate from the Lean proof about the supplied rows.

## A common exclusion theorem with A303462

[Ordered.lean](Ordered.lean) proves that at a literal guarded opportunity an unused target is chosen exactly when its inventory of unused blockers is empty. Successive misses strictly increase along the chain of guarded proper prefixes. The [cross-sequence application](comparison) imports the two actual erasure profiles and identifies their intersection with the sum-stream blockers for every target. This gives a single bound at full windows of both sequences. A one-phase erasure slot requires its own larger set.

The optional cross-sequence check is separate from the main replay. See [comparison/replay.py](comparison/replay.py) for the pinned dependency hashes and build order.

## A collision proved on the greedy sequence

[Collision.lean](Collision.lean) upgrades the two A301743 records to the exact `IsLexEarliest` quantifier. No function of the next six unmatched digits, parity of the term-string length, parity of the unmatched length and the least unused positive value can always determine the next choice.

The proof exhibits a single target 4075 at two **pre-decision** opportunities. After 548 terms the choice is 407. After 606 terms the choice is 4075. Both cuts have head 407514, odd term-string and unmatched lengths, and least unused value 53. The numerical bit saying whether 407 is already used distinguishes the pair. There is no claim that one bit suffices for other cuts or other targets.

[Seed.lean](Seed.lean) derives the twelve-term seed using the method of [PR 385781](https://github.com/lefttosolve2/open-math-agents/pull/385781). [Certify.lean](Certify.lean) proves soundness of a checker for a proposed next term. It verifies the nonzero guard, freshness, and prior use of all required shorter cuts, and updates the exact queue by appending the adjacent sum with its actual carry. The candidate trace comes from [Lars Blomberg's OEIS b-file](https://oeis.org/A301743/b301743.txt). The files Stage120 through Stage606 verify each transition and the intermediate states by Lean kernel reduction. Neither an imported table assertion nor a trusted external evaluator is used. These finite statements do not establish recurrence at arbitrary scales.

## Restrictions on eventual units digits

[Transport.lean](Transport.lean) uses the adjacent sum rule to transport arbitrarily wide digit windows. For each width and lower bound on a returned term's index there is a finite H. Every sufficiently late adjacent sum has a shift of at most H decimal places whose low digits agree with those of a term past that bound. A term containing the end of the sum may be cut internally. If the cut prefix is long, it is itself a late term by guarded truncation. If it is short, shifting past it exposes the preceding term.

[TerminalRanks.lean](TerminalRanks.lean) converts this statement into a necessary condition for an eventual units alphabet R that excludes zero. The allowed transitions go from x to (x+y+c) modulo 10, keeping both endpoints and y in R. The incoming carry c is 0 or 1. A rank strictly increasing along all such transitions rules out R. Indeed, if the units are eventually in R, every fixed number of terminal digits is eventually in R by guarded truncation. Starting with arbitrarily long blocks of rank at least j, the bounded shift theorem gives arbitrarily long blocks of rank at least j+1. The finite maximum rank makes this impossible.

[RankCases.lean](RankCases.lean) checks ten assignments. In particular arbitrarily late units must lie outside {1,2,3,4}, and arbitrarily late units must lie outside {5,6,7,8}. The same holds for any subset of a listed row. These are exclusions, not a classification of which digits recur. The rank proof requires a nonzero units alphabet. It does not exclude a tail of multiples of ten. See [AuditRank.lean](AuditRank.lean).

## Keeping the carry between neighboring digits

[BlockRanks.lean](BlockRanks.lean) handles arbitrary block width. If every fixed number of final windows eventually lies in S, a rank on S cannot strictly increase along every retained edge from x to (x+y+c) mod 10ʷ for y in S and c in {0,1}. There is only one incoming carry per block. All carries inside the block are determined by the addition.

[PairRanks.lean](PairRanks.lean) applies this at width two. Each of the ten listed alphabets A gives all two-digit words with both digits in A. When A excludes zero, a tail with units in A has every fixed suffix eventually in A, by guarded truncation. The kernel checks that each resulting two-digit graph admits a strictly increasing rank, excluding that tail. Each exclusion also applies to every subset. In particular, if the stream were eventually even, zero would have to occur as a units digit arbitrarily late. If eventually odd, nine would have to occur arbitrarily late.

For example, on {2,4,6,8}, an even output tens digit requires no carry from the units position, so the output units digit increases strictly. For {1,3,5,7}, an odd output tens digit forces a carry from the units position, and the output units digit decreases strictly. These two alphabets are not ruled out by treating the two incoming carries as independent choices.

## Smaller representatives and the cost of a failed shift

[Narrow.lean](Narrow.lean) transfers the distinction in [A303462 Average.lean](https://github.com/Magicalliuning/math-research-supplements/blob/3089333880abb3ed4954e238f787849bb808a7ff/increments/erase303/Average.lean) to every intermediate family P for A301743. A value with d+1 digits is stuck if no smaller member of P agrees with it modulo 10ᵈ. Changing the leading digit is permitted. With zero included, a zero remainder never causes this obstruction.

The least attained representative of the suffix of a failed deletion is stuck at exactly the same width. The original leading digit and the lower d positions of the replacement recover the original value. Thus below **every** cutoff X, the count of failed deletions is at most nine times the count of stuck values. The two sets satisfy the same full-growth test.

If the raw stream contains all words but a positive value is omitted, arbitrarily wide stuck values have to occur in every terminal residue class. This gives two exact tests for the original conjecture.

* P has full growth and its stuck members do not.
* The raw stream is disjunctive and one terminal residue class admits a strictly smaller representative with the same last d digits for every sufficiently wide member of P.

Both criteria remain unproved for the actual trajectory. [AuditNarrow.lean](AuditNarrow.lean) checks the seven results.

## Late terms must repeat their trailing-zero count

[ZeroActual.lean](ZeroActual.lean) gives an unconditional obstruction. For every N, there are N ≤ i < j and t such that 10ᵗ divides both a(i) and a(j), while 10ᵗ⁺¹ divides neither. The repeated count t may depend on N. In particular the result neither specifies a recurring digit nor guarantees that any single count occurs infinitely often.

Suppose to the contrary that trailing-zero counts are eventually distinct. After a longer finite delay each new count is unique in the entire sequence. At a cut immediately before a nonzero digit, the part since the preceding strict term boundary is a whole term or a guarded prefix and therefore an attained number. If the word before that cut has a unique trailing-zero count, the matching number pins the starting boundary of the word. See [ZeroOrder.lean](ZeroOrder.lean) and [CutSync.lean](CutSync.lean).

A late adjacent sum has the zero count of its less divisible summand x. The end of that sum must therefore reproduce the entire word x at the start of a later term. The other summand is divisible by 10 to the length of x, so the two summands occupy disjoint positions. If the more divisible summand started with a late term followed by a nonzero digit, this prefix would survive unchanged at the start of the sum. Uniqueness would put that start on an exact term boundary, contradicting the preceding interior cut.

The later terms containing the copies of x thus cannot be consecutive. Their indices advance by at least two per step, whereas the total length of the adjacent sums is at most twice the length of the input terms. This forces the total digit count at doubled indices, after a fixed offset, to grow at most twofold. Dyadic iteration contradicts the divergence of the average term length for an injective sequence. See [ZeroGaps.lean](ZeroGaps.lean), [DigitCount.lean](DigitCount.lean), [Twice.lean](Twice.lean) and [AuditZero.lean](AuditZero.lean).

## Positive proportions of repeated trailing-zero counts

In the first n terms call a position repeated if **a different position among those same n terms** has the same number of trailing decimal zeroes. [Frequency.lean](Frequency.lean) proves that for arbitrarily large n, more than n/128 positions are repeated. This is a statement about the actual finite prefix, with no future observations. It gives no fixed count that has positive frequency and no bound on how large the repeated counts can be.

The proof uses the local version of the unique-cut argument. Write T(n) for the number of digits in the first n terms. If 4 T(n) < T(M), take the least m with T(m) > 2 T(n). Adjacent inputs whose counts are singletons within the first M terms determine distinct marked term positions below m. Except for the last possible position, neighboring marks require a repeated count among the three neighboring positions. All comparisons fit inside the first M terms. With b such repeated positions, the count gives

    2 n ≤ m + 2 R + 6 + 7 b,

where R is the fixed starting index for the cut argument. This is [congestion](Frequency.lean) together with [enough_starts](SparseCost.lean). For large n ≤ M ≤ 3n and b ≤ M/128, this forces T(floor(9n/5)) ≤ 2 T(n). If the claimed percentage failed eventually, applying that bound twice when T(3n) > 8 T(n) would give a contradiction. Hence T(3n) ≤ 8 T(n) eventually. But nearly all zero counts being unique gives T(3n) ≥ n², incompatible with this threefold growth rate. See [Quadratic.lean](Quadratic.lean) and [AuditFrequency.lean](AuditFrequency.lean).

## Complete families of failures, in every arithmetic progression

Suppose the term set has full power-scale growth and a positive value is omitted. [ArithmeticTrees.lean](ArithmeticTrees.lean) shows that for **each fixed depth k and each residue r modulo any positive q**, the following roots p themselves have full power-scale growth.

* p is positive and congruent to r modulo q.
* Every decimal extension 10ᵗ p + z with 0 ≤ t ≤ k and 0 ≤ z < 10ᵗ is attained.
* Every one of those values is stuck simultaneously in **every** family between the term set plus zero and the full prefix dictionary.

In particular each such root gives 10ᵏ consecutive attained values that admit no smaller representative even among all ordinary term prefixes. Appended strings may begin with zero. No ordering by time is claimed. The proof does not assume the full-growth hypothesis has been established for A301743.

The mechanism is related to the [A303462 propagation and interval argument](https://github.com/Magicalliuning/math-research-supplements/blob/ba4ae7867d26322d83a58e10821c0294d857f403/increments/erase303/Thick.lean). Here the proof first works among ordinary prefixes. [ThickFlow.lean](ThickFlow.lean) counts an absent descendant against every incomplete stuck root. Combining this estimate with the missing leading block inequality forces full growth of the complete stuck roots. [RichFailure.lean](RichFailure.lean) uses extra digits to clear the seed and to guard the last cut. A smaller suffix representative in any intermediate family could be truncated to a smaller prefix representative of the root. Appending a bounded number of digits then places the root in the desired arithmetic progression while retaining the required depth.

The resulting `ordinary_progression_test` asks, under full growth, for just one ordinary arithmetic progression where stuck values lack full growth. No particular progression is proved to work. [AuditThick.lean](AuditThick.lean) checks the thirteen results.

## Exact pre-decision horizon, including the shortest admissible remainder

[Lookahead.lean](Lookahead.lean) compares three observables at a cut after n terms. The digits supplied by the first n−1 sums are already known. Their remainder after removing the first n terms is the ordinary decimal expansion of r. For n ≥ 12 we have **r > n**. The queue law makes r greater than every previously selected term, and those n terms are positive and distinct.

* For a candidate no longer than r, an infinite valid continuation with that next value exists exactly when it is positive, unused and a prefix of r leaving either no digit or a nonzero first remaining digit. The continuation need not be greedy.
* If m is the least missing positive integer, then m ≤ r without any length assumption. The cut test is equivalent to actual selection of m and to the existence of the infinite continuation.
* At every n ≥ max(12,10ᵏ), the pre-decision tape extends strictly more than k digits beyond the cut. For all 0 < m < 10ᵏ at once, a guarded match on the resulting infinite stream equals the match on the already known tape. An unused such m admits an infinite continuation exactly on that match.

[QueueLaw.lean](QueueLaw.lean) exposes the existing proof of the finite rule and its continuation witness, adapted from [PR 385781](https://github.com/lefttosolve2/open-math-agents/pull/385781). The application uses the actual lexicographic definition and handles the full-word cut separately. The quantitative horizon says how much is visible. It does not say which words the queue will later offer. [AuditLook.lean](AuditLook.lean) checks the nine results.

## Quantitative costs of stabilizing residues and density constraints for full growth

None of the results below prove or refute the permutation conjecture. They strengthen the unconditional theory around the two endpoints of the growth spectrum: the vanishing-residue tail (`Crossings.Vanishes a`) and full power-scale growth (`FullGrowth (Set.range a)`).

### 1. Vanishing terminal residues ([ZeroCost.lean](ZeroCost.lean), [SlowGrowth.lean](SlowGrowth.lean), [ZeroSparse.lean](ZeroSparse.lean))

* **Subpolynomial range count.** `subpower` (from eventual constancy of every residue mod 10ᵏ, via `Ends.only_zero_limit`) and `subpower_of_vanishes` (directly from `Guarded` and `Vanishes`) show that for every positive integer d there is a constant C with `|range(a) ∩ [0, 10ⁿ)|ᵈ ≤ C · 10ⁿ` for all n.
* **Superpolynomial digit length.** `superpoly_digit_length` deduces that for every d, eventually `d · n · log₁₀(n) ≤ |digitStr a n|`.
* **Sparsity of nonzero digits and forbidden patterns.** If `10ᵏ ∣ a i` for all `i ≥ N`, then `k_sparse_cut` bounds every guarded prefix not divisible by 10ᵏ by the finite seed `< N` (maximum digit length `L_k`). Consequently `no_close_zero_block` rules out `[z] ++ 0ᵐ ++ [x] ++ 0ᵗ ++ [y]` (`z, x, y ≠ 0`, `t < k`, `L_t ≤ m < k`) across any term boundaries past `max r (max N_t N_k) + 1`; in particular for `t = 0`, `z 0ᵐ x y` is forbidden for all `L₁ ≤ m < k` with `L₁` independent of `k`. Summing across terms, `nz_density_zero` proves that the proportion of nonzero digits in `digitStr a n` tends to `0`.
* **Unconditional greedy bounds.** `nz_le_index` proves every post-seed term `a j` has at most `j + 1` nonzero digits (by `Guarded`), and `queue_length_bound` proves `|digitStr a (n + 2)| ≤ |digitStr (sums a) n|` for all `n ≥ 11` (from `actual_queue`).

### 2. Residue-class density constraints for full growth ([MissingEnding.lean](MissingEnding.lean))

For any guarded sequence `a` with `FullGrowth (Set.range a)`, omitting or skewing even a single residue class produces an explicit shifted linear recurrence whose characteristic value at `10` lies strictly below `10`, refuting `FullGrowth`:

* `rare_ending_not_full_growth` and `full_growth_limsup_residue`: every residue class `c mod 10ᵏ` exceeds any rational density `u/v < 1/10ᵏ` at arbitrarily large decimal cutoffs `10ⁿ`.
* `dense_ending_not_full_growth` and `full_growth_liminf_residue`: every residue class `c mod 10ᵏ` falls below any rational density `u/v > 1/10ᵏ` at arbitrarily large decimal cutoffs `10ⁿ`.
* `not_full_growth_of_missing_mod` and `full_growth_to_all_mod`: every residue class `c` modulo **any** positive integer `q` recurs arbitrarily late (not only powers of ten).
* `full_growth_to_all_endings`, `greedy_full_growth_to_disjunctive`, and `greedy_full_growth_failure_everywhere`: for the actual greedy A301743 stream, `FullGrowth (Set.range a)` implies `AllEndings a` and hence `Disjunctive a` (bridging the growth route of [PR 385781](https://github.com/lefttosolve2/open-math-agents/pull/385781) to the disjunctivity input in [PR 400589](https://github.com/lefttosolve2/open-math-agents/pull/400589)). Under a permanent omission it also forces `Loss` to occur in every terminal residue class arbitrarily high up.

[AuditSlow.lean](AuditSlow.lean) checks 10 theorems and [AuditZeroSparse.lean](AuditZeroSparse.lean) checks 27 theorems. All depend only on `propext`, `Classical.choice`, and `Quot.sound` under Lean 4.33.1 with `-DautoImplicit=false -DrelaxedAutoImplicit=false` (verified in a clean 38-module replay on 29 December 2026).

## General-modulus full growth, unconditional queue telescoping, and weak reverse-shift reduction

None of the results below prove or refute the permutation conjecture. They strengthen both the unconditional queue/carry theory and the conditional reduction frontier.

### 1. General-modulus full growth and `Window.H1` bridge ([ModDensity.lean](ModDensity.lean))

Strengthens [MissingEnding.lean](MissingEnding.lean) from power-of-ten moduli `10ᵏ` to every positive modulus `q ≥ 1` and upgrades infinitude to `FullGrowth`:

* **Inhomogeneous recurrence machinery (conditional on `FullGrowth`).** `full_growth_sdiff_of_not`, `margin_of_gap_slack`, `weighted_exp_bound_inhom`, `not_full_growth_exp_bound`, `mod_fiber_card_bounds`, `mod_residue_multiple_bound`, and `mod_single_class_bound`.
* **Every residue class, subword, and exact trailing-zero count has `FullGrowth`.** `full_growth_mod_class` (`∀ q c, 0 < q → c < q → FullGrowth {x ∈ range a | x % q = c}`), `full_growth_word_class` (every finite decimal subword `w` occurs in a full-growth subset of `range a`), and `full_growth_exact_trailing_zeros` (`10ᵗ ∣ x ∧ ¬ 10ᵗ⁺¹ ∣ x` for every `t`).
* **Rational `1/q` density oscillations.** `full_growth_limsup_mod` / `rare_mod_not_full_growth` and `full_growth_liminf_mod` / `dense_mod_not_full_growth` extend the decimal-cutoff density bounds to every `q ≥ 1`.
* **Bridge to [Window.lean](Window.lean) (PR 400065).** `full_growth_to_window_h1` derives `Window.H1` directly from `FullGrowth (Set.range a)`, and `greedy_full_growth_sparse_hits` concludes full surjectivity under `FullGrowth` together with vanishing one-digit-shift failure density (`Window.H2`).

### 2. Unconditional queue telescoping, carries, and `0`-inclusive rules ([QueueCarry.lean](QueueCarry.lean))

* **Exact length identity and logarithmic carry lower bound (unconditional).** For every `n ≥ 11` and `Lag a (n + 1) r`, `queue_length_telescoping` proves `(D r).length + 1 = ∑ i < n, ((D (a i + a (i + 1))).length - (D (a (i + 1))).length)`, and `queue_carry_log_lower` deduces `Nat.log 10 n + 2 ≤ ∑ ...`.
* **Infinitely many overflows and proper cuts (unconditional).** `infinitely_many_overflows` removes the surjectivity assumption of `Inventory.late_carry`; `infinitely_many_descents_or_carries` yields infinitely many descents or length-increasing carries; `infinitely_many_proper_cuts` yields `a (n + 1) < r` infinitely often (via `NoTail.no_fibonacci`).
* **Eventual `0`-inclusive terminal constraints (unconditional).** `sum_suffix_in_alphabet_or_seed` and `zero_d_adjacent_hits_seed` constrain late pairs ending in `d` when `a i % 10 ∈ {0, d}` eventually; `div5_pair_constraint` shows that if `5 ∣ a i` eventually then late terms ending in `5` satisfy `5 ∣ (a i / 10)` and late `{0, 5}` adjacent pairs satisfy `5 ∣ (a i / 10 + a (i + 1) / 10)` or hit finitely many early `5`-ending suffixes.
* **Vanishing-tail queue laws (conditional on `Vanishes`).** `pending_length_unbounded_of_vanishes` (under `Valid ∧ Vanishes`) shows the unmatched pending suffix length is unbounded, and `queue_vanishes_of_vanishes` (under `IsLexEarliest ∧ Vanishes`) shows every sufficiently late queue remainder `r` is divisible by `10ᵏ` with `(D r).length > k`.

### 3. Strict weakening of `Shift.lean` and coupled-window reduction ([ReverseShift.lean](ReverseShift.lean))

* **`WeakReverseShift` replaces `(Shift.H1, Shift.H2)` (PR 400172).** Drops both the right deficit `R` and the uniform constant `c` to the single `liminf = 0` condition `∀ L K, ∃ n ≥ K, ∃ M, L * (B n M).card < (A n M).card`. `weak_of_shift` and `shift_of_weak` relate it to `Shift` and `R1.H2.R2.H2`, and `perm_of_growth_and_weak_shift` derives the exact `OMA.S_oeis_a301743` permutation statement under `R1.H2.R2.H1` and `WeakReverseShift`.
* **Density and coupled-window corollaries.** `reverse_deficit_le_ten_missing` proves `(B n M).card ≤ 10 * (10ⁿ - (A n M).card)` for any `S ⊆ range (10ⁿ)`; `perm_of_limsup_density_one` derives surjectivity if `Prefixes a 12` has upper decimal density `1`; `leading_block_coupled` weakens `Window.lean` so `H1` and `H2` only need to hold simultaneously at arbitrarily large windows `(n, n + k)`.

[AuditModDensity.lean](AuditModDensity.lean) checks 16 theorems, [AuditQueueCarry.lean](AuditQueueCarry.lean) checks 10 theorems, and [AuditReverseShift.lean](AuditReverseShift.lean) checks 6 theorems (32 total). All depend only on `propext`, `Classical.choice`, and `Quot.sound` under Lean 4.33.1 with `-DautoImplicit=false -DrelaxedAutoImplicit=false` (verified in a clean 45-module replay on 29 December 2026).

## Weakened marker reductions, sharp 1/24 repeated-zero frequency, and vanishing-tail valuation-gap laws

None of the results below prove or refute the permutation conjecture.

### 1. Weakened marker and interior-marker reductions ([WeakMarker.lean](WeakMarker.lean))

Strictly weakens the terminal-marker hypothesis `R1.H2.R3.H2` of [Marker.lean](Marker.lean) (PR 400589) and bridges `FullGrowth` directly into the disjunctive-stream route:

* **`WeakMarkerH2` and `WeakInteriorMarkerH2`.** Allows the marker `w` and finite exception cutoff `I` to depend on the target `m`, permits empty `w`, and replaces exact whole-term shifts with prefix witnesses (`peel_to_prefix`, `peel_marked_prefix`).
* **Implication and full-growth bridges.** `weak_of_marker` recovers `WeakMarkerH2` from `R1.H2.R3.H2`; `main_weak_marker` and `main_weak_interior_marker` derive `R1.H2` from `R1.H2.R3.H1`; `growth_implies_r3_h1`, `perm_of_growth_and_weak_marker`, and `perm_of_growth_and_weak_interior_marker` conclude surjectivity under `FullGrowth` plus either weakened marker condition.

### 2. Even-tail carry obstructions and vanishing-residue valuation-gap laws ([TerminalZero.lean](TerminalZero.lean))

* **Eventual evenness constraints.** `even_tail_no_odd_before_nz` shows that if `2 ∣ a i` eventually on a guarded stream, no odd digit precedes a nonzero digit past seed length; `even_tail_carry_hits_seed` shows that on A301743 every late non-multiple-of-10 term has an even tens digit, and any carrying adjacent pair of such terms forces a finite early seed term with odd tens digit and units digit in `{2, 4, 6}`.
* **Vanishing-tail valuation-gap laws.** `vanishes_trailing_gap` enforces `10ᵏ ∣ (b / 10)` on long significant parts `b` under eventual `10ᵏ` divisibility; `vanishes_close_val_forces_small_term`, `vanishes_close_val_forces_small_term_down`, and `vanishes_equal_val_carry_forces_term` force explicit two-nonzero-digit terms and early seed witnesses whenever adjacent late long terms have close trailing-zero counts or carry at equal trailing-zero count.

### 3. Sharpened unconditional frequency of repeated trailing-zero counts: `1/128 → 1/24` ([SharpFrequency.lean](SharpFrequency.lean))

* `quadratic_third`, `upper_24`, `clash_pell_or` (using the Pell convergent `99/70` of `√2`, `99² = 2 · 70² + 1`), `positive_upper_24`, `greedy_frequency_24`, and `repeated_frequency_24` prove unconditionally that for every `N` there exists `n ≥ N` with `n < 24 * (repeated a n).card` (density `> 4.167%`, a `5.33×` improvement over `1/128` in [Frequency.lean](Frequency.lean)).

[AuditWeakMarker.lean](AuditWeakMarker.lean) checks 8 theorems, [AuditTerminalZero.lean](AuditTerminalZero.lean) checks 6 theorems, and [AuditSharpFrequency.lean](AuditSharpFrequency.lean) checks 6 theorems (20 total). All depend only on `propext`, `Classical.choice`, and `Quot.sound` under Lean 4.33.1 with `-DautoImplicit=false -DrelaxedAutoImplicit=false` (verified cleanly with zero warnings in a 54-module replay on 29 December 2026).

## Unconditional nonzero-digit conservation, Kummer carry balance, and mod-9 queue invariant

None of the results below prove or refute the permutation conjecture. [NonzeroFlow.lean](NonzeroFlow.lean) establishes two exact unconditional conservation laws for the A301743 greedy queue remainder `r` (`Lag a (n + 1) r`, `n ≥ 11`):

* **Nonzero-digit conservation and deficit floor.** `nz_add_carry_le`, `nzDeficit_of_same_val_no_overflow`, `nzDeficit_pos_of_carry_overlap`, `queue_nz_conservation` (`nz r + ∑ i < n, nzDeficit (a i) (a (i + 1)) = ∑ i ∈ Ico 1 n, nz (a i)`), `queue_nz_step`, `queue_nz_deficit_lt_sum`, `queue_nz_plus_deficit_ge`, and `bounded_nz_forces_linear_deficits` (if `nz r` and `nz (a i)` remain bounded by `C`, then positive nonzero-digit overlap deficits occur with linear lower density `≥ (n - 1 - C) / (2 * C)`).
* **Kummer carry conservation and mod-9 queue invariant.** `kummer_carries`, `carries_pos_of_unit_carry`, `queue_digitSum_conservation` (`digitSum r + 9 * ∑ i < n, carries (a i) (a (i + 1)) = ∑ i ∈ Ico 1 n, digitSum (a i)`), `queue_digitSum_step`, `queue_mod_nine_invariant` (`r % 9 = (∑ i ∈ Ico 1 n, a i) % 9`), `queue_carry_budget_lt`, and `queue_digitSum_length_bound` (coupling Kummer carries with `QueueCarry.queue_length_telescoping`).

[AuditNonzeroFlow.lean](AuditNonzeroFlow.lean) checks all 15 theorems. All depend only on `propext`, `Classical.choice`, and `Quot.sound` under Lean 4.33.1 with `-DautoImplicit=false -DrelaxedAutoImplicit=false` (verified cleanly with zero warnings in a 33-module replay on 29 December 2026).

## Unbounded significant parts and coprime-to-10 divisibility obstructions

None of the results below prove or refute the permutation conjecture. [UnboundedSig.lean](UnboundedSig.lean) proves two families of unconditional obstructions for every `Valid` (or `Valid ∧ Guarded`) sequence and specializes them to the actual OEIS A301743 greedy sequence:

* **Unbounded significant-part width and size (`no_bounded_sig_width`, `unbounded_sig_length`, `unbounded_sig_part`, `greedy_unbounded_sig_length`, `greedy_unbounded_sig_part`).** Using only `Valid a` and `Crossings.deep_cuts`, no fixed index `L` can eventually bound the position of the last nonzero digit of `a i`. Stripping trailing decimal zeroes (`sigPart (a i) = a i / 10 ^ v10 (a i)`) yields terms of unbounded decimal length and unbounded size.
* **Guarded-prefix modular transition obstructions (`guarded_mod_set_digit_constraint`, `no_eventually_in_mod_independent_set`, `guarded_mod_digit_constraint`, `no_eventually_const_mod_of_no_digit_sol`, `greedy_no_eventually_mod11_eq5`).** If `a i % q` eventually lies in a residue set `P` having no transition `c → (10^t * (10 * c + d)) % q` (`1 ≤ d ≤ 9`), a late nonzero digit past the seed length yields a contradiction.
* **Coprime-to-10 divisibility obstructions (`coprime10_dvd_tail_digits`, `no_eventually_divisible_coprime10`, `no_eventually_divisible_large_coprime_part`, `greedy_no_eventually_divisible_coprime10`, `greedy_no_eventually_divisible_large_coprime_part`, `greedy_no_eventually_divisible_prime_ge_11`, `greedy_no_eventually_divisible_21_27_49`, `greedy_div3_7_9_tail_digits`).** For every modulus `q` having a divisor `m ≥ 10` coprime to `10` (in particular every prime `p ≥ 11`, as well as `21`, `27`, `49`, and all their multiples), A301743 contains infinitely many terms not divisible by `q`. For the remaining coprime-to-10 moduli `q ∈ {3, 7, 9}`, eventual divisibility forces every decimal digit past the seed length `L` to be divisible by `q` (`{0, 3, 6, 9}`, `{0, 7}`, or `{0, 9}`).

[AuditUnboundedSig.lean](AuditUnboundedSig.lean) checks all 18 theorems. All depend only on `propext`, `Classical.choice`, and `Quot.sound` under Lean 4.33.1 with `-DautoImplicit=false -DrelaxedAutoImplicit=false` (verified cleanly with zero warnings in a 32-module replay on 29 December 2026).

## Unconditional Fibonacci length ceilings, quadratic carry bounds, zero-carry descent dichotomy, and exact prefix-loss complement bound

None of the results below prove or refute the permutation conjecture. [QueueBounds.lean](QueueBounds.lean) establishes four unconditional theorem families for OEIS A301743:

* **Exact Fibonacci length ceiling (`len_add_le_max_succ`, `term_len_le_lag`, `queue_len_step`, `queue_len_step_le_prev_add`, `queue_len_at_11`, `queue_len_le_fib`, `term_len_le_fib`, `term_lt_pow_fib`).** For every `n ≥ 12`, the pending queue remainder length satisfies `|D r_{n+1}| ≤ |D r_n| + |D r_{n-1}|` with base length `|D r_{11}| = 4`, yielding the explicit unconditional upper bounds `|D r_n| ≤ 6 * Nat.fib (n - 10)`, `|D (a n)| ≤ 6 * Nat.fib (n + 1)`, and `a n < 10 ^ (6 * Nat.fib (n + 1))`.
* **Quadratic conservation ceilings (`greedy_nz_le_index_all`, `queue_nz_plus_deficit_le_quad`, `queue_nz_le_quad`, `queue_deficit_le_quad`, `queue_digitSum_plus_carries_le_quad`, `queue_carries_le_quad`).** Combining `ZeroCost.nz_le_index` (`nz (a j) ≤ j + 1` for all `j`, including the 12-term seed) with [NonzeroFlow.lean](NonzeroFlow.lean) gives `2 * (nz r + ∑ i < n, nzDeficit (a i) (a (i + 1))) ≤ (n - 1) * (n + 2)` and `2 * ∑ i < n, carries (a i) (a (i + 1)) ≤ (n - 1) * (n + 2)` for every `n ≥ 11`.
* **Zero-carry overflow law and carry/linear-descent dichotomy (`carries_pos_of_len_gt_max`, `len_add_eq_max_of_carries_zero`, `no_late_carries_linear_descents`, `greedy_infinitely_many_carries_or_linear_descents`).** Any decimal length overflow forces at least one base-10 carry; unconditionally, either A301743 has infinitely many base-10 carries, or cumulative digit-length descents grow linearly (`n ≤ 9 * ∑ i < n, (|D (a i)| - |D (a (i + 1))|) + C`).
* **Exact prefix-loss complement bound (`loss_add_prefixes_le_pow`, `loss_add_prefixes_lt_pow`, `density_one_implies_window_h2`).** For every right-truncation-closed predicate `P`, failed one-digit left shifts satisfy `(B n).card + (A n).card ≤ 10^n` (strict when `(A n).card < 10^n`), directly bridging asymptotic prefix density `1` to `Window.H2`.

[AuditQueueBounds.lean](AuditQueueBounds.lean) checks all 21 theorems. All depend only on `propext`, `Classical.choice`, and `Quot.sound` under Lean 4.33.1 with `-DautoImplicit=false -DrelaxedAutoImplicit=false` (verified cleanly with zero warnings in a 34-module replay on 29 December 2026).

## Modular DAG obstructions, unconditional polynomial `O(n³)` length ceilings, eventual-divisor classification, and zero-producing carry budgets

None of the results below prove or refute the permutation conjecture. Four new verified modules strengthen the unconditional arithmetic, modular, and growth-bound theory of OEIS A301743:

### 1. Guarded-prefix modular DAGs and coprime/LTE/repunit residue exclusions ([ModObstructions.lean](ModObstructions.lean))

* **Modular DAG `nz`-bound (`guarded_mod_dag_bounds_nz`).** If `a i % q ∈ P` eventually on a `Valid ∧ Guarded` stream and `rank ≤ R` strictly increases along every transition `c → (10^t * (10 * c + d)) % q` (`1 ≤ d ≤ 9`) within `P`, then every late term satisfies `nz (a i) ≤ L + 1 + R`.
* **9-locking, repunit, 3-adic LTE, and mod-21/63/99 exclusions.** `greedy_no_eventually_mod_9m_mul_m` rules out eventual constancy of `a i % (9 * m)` at every multiple of `m` (for all `m` coprime to `10` with `¬ (m ∣ 9)`), `greedy_no_eventually_repunit_mul_m` rules out multiples of `m ∣ (10^k - 1)`, `greedy_div3_forces_mod27_oscillation` shows eventual `3 ∣ a i` forces `a i % 27` to oscillate, `greedy_div7_forces_mod3_oscillation` / `greedy_div7_avoid_mod3_bounds_nz` show eventual `7 ∣ a i` forces `a i % 3` to oscillate (and avoiding any mod-3 class forces `nz (a i) ≤ L + 2`), `greedy_mod9_const_rules_out_mod7_0_and_4` rules out `0, 4 mod 7` under constant mod 9, and `greedy_no_eventually_mod99_ne10` rules out 90 of the 99 residue classes mod 99.

### 2. Unconditional `O(n²)` zero-run/valuation and `O(n³)` decimal-length ceilings ([PolyLength.lean](PolyLength.lean))

Collapses the unconditional upper bounds on OEIS A301743 from exponential Fibonacci ceilings ([QueueBounds.lean](QueueBounds.lean)) down to explicit low-degree polynomials:

* **Universal base-10 zero-run carry law (`maxZeroRun_add_le`).** For all positive integers `x, y > 0`, `maxZeroRun (D (x + y)) ≤ max (maxZeroRun (D x)) (maxZeroRun (D y)) + carries x y`.
* **Polynomial ceilings on OEIS A301743.** Telescoping `sumZeroRun_step` against `QueueBounds.queue_carries_le_quad` proves unconditionally for every `n : ℕ`:
  * `2 * maxZeroRun (D (a n)) ≤ n * (n + 1) + 4` (`term_zeroRun_le_quad`, `O(n²)`),
  * `2 * v10 (a n) ≤ n * (n + 1) + 4` (`term_v10_le_quad`, `O(n²)`),
  * `2 * (D (a n)).length ≤ (n + 1) * (n * (n + 1) + 6)` (`term_len_le_cubic`, `O(n³)`),
  * `a n < 10 ^ ((n + 1) * (n * (n + 1) + 6))` (`term_lt_pow_cubic`),
  * `O(n⁴)` bounds on `(digitStr a n).length` and pending queue remainder length `(D r).length` (`digitStr_len_le_quartic`, `queue_len_le_quartic`).

### 3. Complete eventual-divisor dichotomy and degree-dropping bounds under `10 ∣ a i` ([DivisorSparsity.lean](DivisorSparsity.lean))

* **Complete eventual-divisor classification (`greedy_eventual_dvd_forces_div10_or_eq_three`).** Unconditionally on OEIS A301743, for **every** integer `m > 1`, if `m ∣ a i` eventually then either `m = 3` or `Nat.lcm m 10 ∣ a i` holds for infinitely many `i` (in particular `7 ∣ a i` forces `70 ∣ a i` i.o., `9 ∣ a i` forces `90 ∣ a i` i.o., and `2` or `5` forces `10 ∣ a i` i.o.).
* **Exponential sparsity and failure of `FullGrowth` (`greedy_dvd_seven_levels_le`, `greedy_dvd_nine_levels_le`, `greedy_dvd_three_levels_le`, `greedy_dvd_three_seven_nine_not_fullGrowth`).** Eventual divisibility by `7` or `9` forces `(levels (Set.range a) n).card ≤ S + (n + 1) * 10^(L + 1) * 2^n`; eventual `3 ∣ a i` forces `≤ S + (n + 1) * 10^(L + 1) * 4^n`; hence `FullGrowth (Set.range a)` rules out eventual divisibility by `3`, `7`, or `9`.
* **Degree-dropping ceilings under eventual `10 ∣ a i` (`no_adj_nz_of_div10`, `maxZeroRun_add_le_of_no_adj_nz`, `v10_add_le_succ_of_no_adj_nz`, `div10_linear_zeroRun`, `div10_linear_v10`, `div10_quad_len`).** Eventual `10 ∣ a i` excludes adjacent nonzero digits past the seed prefix `L`, yielding a carry-independent constant-step law `maxZeroRun (D (x + y)) ≤ max (maxZeroRun (D x)) (maxZeroRun (D y)) + (2 * L + 3)`, collapsing `maxZeroRun` and `v10` from `O(n²)` to linear `O(n)` and `(D (a n)).length` from `O(n³)` to quadratic `O(n²)`.

### 4. Zero-producing carries, joint `maxZeroRun + nz` budgets, and linear-length regimes ([ZeroCarries.lean](ZeroCarries.lean))

* **Exact base-10 carry/nonzero-digit prefix invariant (`zc_add_nzM_add_carryAt_le`, `zeroCarries_add_nz_le`).** For all `x, y, M : ℕ`, `zc x y M + nzM (x + y) M + carryAt x y M ≤ nzM x M + nzM y M`, yielding `zeroCarries x y ≤ min (carries x y) (nzDeficit x y)` and sharpening `PolyLength` to `maxZeroRun (D (x + y)) ≤ max (maxZeroRun (D x)) (maxZeroRun (D y)) + zeroCarries x y` (`maxZeroRun_add_le_zeroCarries`, `maxZeroRun_add_le_nzDeficit`).
* **Joint conservation ceiling and two-degree collapse under bounded `nz` (`sumZeroRun_add_queue_nz_le`, `term_zeroRun_add_nz_le`, `bounded_nz_implies_linear_len`, `div7_avoid_mod3_implies_linear_len`).** For every `n ≥ 11`, `sumZeroRun a n + nz r ≤ 2 + ∑ i ∈ Ico 1 n, nz (a i)`. Any uniform bound `nz (a i) ≤ K` (including `7 ∣ a i` avoiding a residue mod 3) collapses decimal length by two full degrees to linear `(D (a n)).length ≤ K * (K * n + 3)`.
* **Unconditional zero-producing-carry / linear-length dichotomy (`greedy_infinitely_many_zeroCarries_or_linear_len`).** Unconditionally, either infinitely many adjacent sums contain a zero-producing carry (`0 < zeroCarries (a i) (a (i + 1))`), or `maxZeroRun` and `v10` are uniformly bounded, `¬ Vanishes a`, and `(D (a n)).length = O(n)`.

[AuditModObstructions.lean](AuditModObstructions.lean) checks 12 theorems, [AuditPolyLength.lean](AuditPolyLength.lean) checks 19 theorems, [AuditDivisorSparsity.lean](AuditDivisorSparsity.lean) checks 19 theorems, and [AuditZeroCarries.lean](AuditZeroCarries.lean) checks 18 theorems (68 new theorems total). All depend only on `propext`, `Classical.choice`, and `Quot.sound` under Lean 4.33.1 with `-DautoImplicit=false -DrelaxedAutoImplicit=false` (verified cleanly with zero warnings in an independent fresh-directory replay on 29 December 2026).

## Exact four-term nonzero-digit conservation, parent-chain `v10` equivalence, decimal-length variation, universal modular sparsity, `v10`-vs-`avg_nz` uncertainty, and queue-head prefix exposure

None of the results below prove or refute the permutation conjecture. Six new verified modules (101 theorems total) establish exact conservation laws, parent-chain equivalences, modular exponential sparsity, unconditional uncertainty principles, and queue-head prefix exposure laws for OEIS A301743:

### 1. Exact four-term nonzero-digit conservation and overlap balance ([ExactFlow.lean](ExactFlow.lean))

* **Exact base-10 addition balance (`nz_add_overlap_add_zeroCarries_eq`, `nz_four_term_exact`, `nzDeficit_eq_four_terms`, `zero_nzDeficit_iff`).** For all `x, y : ℕ`, `nz (x + y) + overlap x y + zeroCarries x y = nz x + nz y + freeCarryDeaths x y`, and `nzDeficit x y` decomposes into four explicit nonnegative channels: `zeroCarries x y + noCarryOverlap x y + carryContinueOverlap x y + carryAbsorbs x y`, with `carryStarts x y = freeCarryDeaths x y + carryAbsorbs x y` and `overlap x y = carryStarts x y + noCarryOverlap x y + carryContinueOverlap x y`.
* **Universal free-carry-death bound (`freeCarryDeaths_le_zeroCarries_add_adjNz`, `nz_add_overlap_le_add_adjNz`).** Every free carry death occurs immediately left of a zero-producing carry or inside an adjacent nonzero pair of `x + y`, giving `freeCarryDeaths x y ≤ zeroCarries x y + adjNz (x + y)`.
* **Exact conservation on OEIS A301743 (`exact_nz_conservation_law`, `exact_overlap_balance_law`, `sumZeroRun_add_queue_nz_add_rest_le`, `greedy_overlap_budget_le_nz_add_adjNz`, `sum_adjNz_div10_le`).** Upgrades `NonzeroFlow` and `ZeroCarries` to exact four-term conservation, sharpens the joint `sumZeroRun + nz r` budget by all three overlap/absorption channels, and proves linear `adjNz` ceilings under eventual `10 ∣ a i`.

### 2. Guarded parent-chain decomposition, exact `maxZeroRun`/`v10` equivalence, and average-`v10` linear length ([ParentChain.lean](ParentChain.lean))

* **Guarded parent step (`greedy_parent_step`, `single_nz_zeroRun_and_zeros`).** Every post-seed term `a n` (`n ≥ 12`) with `10 ≤ sigPart (a n)` descends directly to an earlier term `a i = sigPart (a n) / 10` (`i < n`), satisfying `zeros (a n) = zeros (a i) + v10 (a n)` and `nz (a n) = nz (a i) + 1`.
* **Exact `maxZeroRun ≤ sup v10` law and equivalence (`greedy_maxZeroRun_le_sup_v10`, `greedy_bounded_v10_iff_bounded_maxZeroRun`).** Unconditionally for every `n ≥ 6`, `maxZeroRun (D (a n)) ≤ (Finset.range (n + 1)).sup (fun i => v10 (a i))`, giving the exact equivalence `(∃ B, ∀ n, v10 (a n) ≤ B) ↔ (∃ B, ∀ n, maxZeroRun (D (a n)) ≤ B)`.
* **Total-zero bounds, linear-length collapse, and 3× sharper cubic ceiling (`greedy_zeros_le_sum_v10`, `greedy_len_le_nz_add_sum_v10`, `greedy_bounded_v10_implies_linear_len`, `greedy_avg_v10_implies_linear_len`, `greedy_len_le_cubic_sharp`).** Bounded average `v10` forces linear decimal length `(D (a n)).length ≤ (C + 1) * n + 2`; unconditionally, summing `v10 (a i)` along the parent chain sharpens the cubic leading constant from `1/2 · n³` ([PolyLength.lean](PolyLength.lean)) to `1/6 · n³`.
* **Eventual `10 ∤ a i` sparsity (`no_zeros_past_seed_of_not_div10`, `not_div10_eventually_bounded_zeros`, `not_div10_eventually_levels_le`, `not_div10_eventually_not_fullGrowth`, `fullGrowth_forces_div10_io`).** Avoiding multiples of `10` eventually bounds total zeros per term, forces `(levels (Set.range a) n).card = O((n + 1) · 9^n)`, and contradicts `FullGrowth (Set.range a)`.

### 3. Exact decimal-length variation, top-carry / descent decomposition, and linear queue regimes ([LengthVariation.lean](LengthVariation.lean))

* **Exact queue-length conservation (`lenDrop_add_topCarry_eq_excess`, `topCarry_le_one`, `topCarry_eq_one_iff`, `queue_len_eq_drops_add_topCarries`, `queue_len_add_term_len_eq_rises_add_topCarries`, `queue_len_total_variation_exact`).** For every `n ≥ 11` with `Lag a (n + 1) r`, `(D r).length + 1 = ∑_{i < n} lenDrop (a i) (a (i + 1)) + ∑_{i < n} topCarry (a i) (a (i + 1))` and `(D r).length + (D (a n)).length = ∑_{i < n} lenRise (a i) (a (i + 1)) + ∑_{i < n} topCarry (a i) (a (i + 1))`.
* **Historical peak ceiling and drop-controlled linear bounds (`past_term_len_le_queue_add_curr`, `past_sup_len_le_queue_add_curr`, `queue_len_le_n_add_drops`, `next_term_len_le_n_add_drops`, `bounded_avg_drops_implies_linear_queue_and_term`).** Every past term `a i` (`i ≤ n`) satisfies `(D (a i)).length ≤ (D r).length + (D (a n)).length + 1`, and bounded average length drops force linear queue and term lengths.
* **Unconditional drop / top-carry dichotomy (`greedy_drop_topCarry_log_lower`, `no_late_drops_implies_linear_len_and_inf_topCarries`, `no_late_topCarries_implies_inf_drops`, `greedy_infinitely_many_drops_or_linear_and_topCarries`).** Unconditionally, either length drops occur infinitely often, or decimal lengths are linear (`|D r_n| ≤ n + C`) and top-digit carries occur infinitely often.

### 4. Universal modular exponential sparsity and residue surjectivity from `FullGrowth` ([ResidueSparsity.lean](ResidueSparsity.lean))

* **Adaptive forbidden-block counting and guarded-cut exclusion (`card_allowed_blocks_le`, `avoid_mod_forbids_block`, `greedy_avoid_mod_levels_le`).** Avoiding **any** single residue class `r (mod m)` (`m ≥ 1, r < m`) eventually on OEIS A301743 forbids a prefix-dependent `B`-digit block (`B = (D m).length + 1`) at every shift past seed width `L`, forcing `(levels (Set.range a) n).card ≤ S + (n + 1) * 10^(L + 2 * B) * (10^B - 1)^(n / B)`.
* **Residue surjectivity and unbounded `v10` from `FullGrowth` (`not_fullGrowth_of_block_avoid`, `greedy_avoid_mod_not_fullGrowth`, `fullGrowth_hits_every_residue`, `fullGrowth_hits_every_pow_ten`, `fullGrowth_unbounded_v10_and_zeroRun`).** `FullGrowth (Set.range a)` forces A301743 to hit every residue class `r (mod m)` (`∀ m ≥ 1, r < m`) infinitely often, hence every power `10^t` infinitely often and unbounded `v10` and `maxZeroRun`.

### 5. Unconditional `v10`-vs-`avg_nz`-vs-`nzDeficit` uncertainty laws ([NzLengthTradeoff.lean](NzLengthTradeoff.lean))

* **Sparse-digit counting and low-`nz` ceiling (`len_le_nz_mul_maxZeroRun_succ`, `card_range_pow_ten_nz_le`, `card_range_pow_ten_nz_le_min`, `card_nz_le_and_maxZeroRun_le`, `greedy_low_nz_card_le`, `greedy_sum_nz_ge_of_low_cutoff`).** For all `L, k : ℕ`, `#({x < 10^L | nz x ≤ k}) ≤ min ((9 * L + 1)^k) (10^L)`. Combining with `ParentChain.greedy_maxZeroRun_le_sup_v10` bounds `#({i ∈ [6, n) | nz (a i) ≤ k})` by `min ((9 * k * (V_n + 1) + 1)^k) (10^(k * (V_n + 1)))` where `V_n = sup_{j < n} v10 (a j)`.
* **Power-law uncertainty principle (`greedy_avg_nz_v10_uncertainty`, `subpoly_pointwise_implies_sup`, `greedy_bounded_v10_forces_nz_tendsto_top`, `greedy_bounded_v10_forces_log_sum_nz`, `greedy_subpoly_v10_forces_superlinear_nz`).** Bounded average `nz` (`∑_{i < n} nz (a i) ≤ K * n`) forces polynomial valuation growth `n ≤ 12 + 2 * (18 * K * (V_n + 1) + 1)^(2 * K)`. Consequently, bounded `v10` forces `nz (a n) → ∞` and explicit logarithmic Cesàro growth `∑ nz ≥ Ω(n log n / (B + 1))`, while merely sub-polynomial `v10` (`v10 (a n) = o(n^ε)`) already forces `(∑_{i < n} nz (a i)) / n → ∞`.
* **Coupling with `ExactFlow` and `LengthVariation` (`greedy_sum_nz_eq_queue_add_deficit_add_one`, `greedy_drops_add_deficit_add_n_ge_sum_nz`, `greedy_queue_add_deficit_uncertainty`, `greedy_subpoly_v10_forces_superlinear_queue_or_deficit`, `greedy_subpoly_v10_and_linear_queue_forces_superlinear_deficit`, `greedy_subpoly_v10_and_bounded_avg_drops_forces_superlinear_deficit`, `greedy_bounded_v10_and_linear_queue_forces_log_deficit`).** Under sub-polynomial `v10` and linear queue length (or bounded average length drops), the average per-step addition-collision deficit `(zeroCarries + noCarryOverlap + carryContinueOverlap + carryAbsorbs)(a i, a (i + 1))` diverges to `+∞`.

### 6. Unconditional queue-head prefix exposure and exact guarded-cut multiplicity bounds ([QueueExposure.lean](QueueExposure.lean))

* **Exact guarded-prefix counting and queue-head exposure (`card_guarded_prefix_lengths_eq`, `card_strict_guarded_prefix_lengths_eq`, `queue_prefix_unexposed_card_le`, `queue_prefix_hits_expose_term_prefix`, `queue_prefix_nz_hits_expose_term_prefix`, `queue_prefix_io_exposes_term_prefix_io`, `queue_head_recurrence_exposes_term_prefix`).** Every nonzero-headed word `v = e :: u` (`e ≠ 0`) has **exactly** `nzList v - 1` strict guarded prefixes; hence at most `nzList v - 1` steps `n ≥ 11` can place `v <+: D r_n` without exposing `v <+: D (a (n + 1))`. Infinitely many queue-head hits (or a single hit plus recurrence on unexposed hits) force term-prefix exposure.
* **Exact guarded-cut ceiling for missing integers and direct surjectivity criterion (`missing_val_guarded_cut_card_le`, `guarded_cut_hits_force_membership`, `single_nz_guarded_cut_immediate`, `all_guarded_cuts_nz_times_implies_surjective`, `missing_forbids_nonzero_prefixed_extension`, `minimal_missing_never_guarded_cut_late`).** Every missing `x > 0` (`∀ i, a i ≠ x`) can be a valid guarded cut `Cut r_n x` (`n ≥ 11`) at most `nz x - 1` times in total (0 times for `x = d * 10^t` once `Cut r_n x` occurs, and 0 times past exhaustion of `{1, ..., x - 1}`, where every queue-head hit `D x <+: D r_n` must extend by `0` in both `D r_n` and `D (a (n + 1))`).

[AuditExactFlow.lean](AuditExactFlow.lean) checks 26 theorems, [AuditParentChain.lean](AuditParentChain.lean) checks 16 theorems, [AuditLengthVariation.lean](AuditLengthVariation.lean) checks 18 theorems, [AuditResidueSparsity.lean](AuditResidueSparsity.lean) checks 8 theorems, [AuditNzLengthTradeoff.lean](AuditNzLengthTradeoff.lean) checks 18 theorems, and [AuditQueueExposure.lean](AuditQueueExposure.lean) checks 15 theorems (101 new theorems total). All depend only on `propext`, `Classical.choice`, and `Quot.sound` under Lean 4.33.1 with `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true` (verified cleanly with zero warnings in an independent fresh-directory replay on 30 December 2026).

## Full-growth word recurrence, unconditional length/term/significant-part lower bounds, Kummer-carry uncertainty, weighted right-branching telescoping series, and minimal-stuck transfer

None of the results below prove or refute the permutation conjecture. Two new verified modules (32 theorems total) tighten the unconditional lower bounds, Kummer-carry uncertainty laws, and prefix/stuck-set transfer theory for OEIS A301743:

### 1. Term-level word recurrence, unconditional lower bounds, and Kummer-carry × `v10` uncertainty ([DigitSumSigBounds.lean](DigitSumSigBounds.lean))

* **Term-level decimal word recurrence from `FullGrowth` (`fullGrowth_implies_term_infix_io`, `fullGrowth_implies_raw_disjunctive`).** Applying `ResidueSparsity.fullGrowth_hits_every_residue` modulo `10^(w.length + 1)` to `ofDigits 10 (1 :: w).reverse` proves that `FullGrowth (Set.range a)` alone forces every finite decimal word `w` (`∀ d ∈ w, d < 10`) to occur inside `D (a i)` for infinitely many `i`, hence raw-stream disjunctivity.
* **Unconditional decimal-length, term-sum, and `(sup v10 + 1) * ∑ nz` lower bounds (`greedy_sum_len_lower_uncond`, `greedy_sum_len_ico6_lower_uncond`, `greedy_sum_terms_lower_uncond`, `greedy_sum_len_le_sum_nz_mul_sup_v10_succ`, `greedy_sup_v10_mul_sum_nz_log_lower`).** Completely unconditionally from injectivity: `(k + 1) * (n - 10^k) ≤ ∑_{i < n} (D (a i)).length`, `n * (n + 1) ≤ 2 * ∑_{i < n} a i`, and `(k + 1) * (n - 6 - 10^k) ≤ (sup_{j < n} v10 (a j) + 1) * ∑_{i < n} nz (a i)`.
* **Unconditional quadratic lower bound on `∑ sigPart (a i)` (`greedy_sigPart_fiber_le`, `greedy_sigPart_le_card`, `greedy_sum_sigPart_lower`, `greedy_bounded_v10_forces_quad_sum_sigPart`, `greedy_subquad_sigPart_forces_unbounded_v10`).** For every `n : ℕ`, `n * n ≤ 2 * (sup_{j < n} v10 (a j) + 1) * ∑_{i < n} sigPart (a i) + (sup_{j < n} v10 (a j) + 1) * n`; hence bounded `v10` forces quadratic `∑ sigPart ≥ Ω(n²)` while sub-quadratic `∑ sigPart` forces unbounded `v10`.
* **Kummer-carry × `v10` × queue-length uncertainty (`greedy_queue_len_add_carries_ge_sum_nz`, `greedy_subpoly_v10_forces_superlinear_queue_or_carries`, `greedy_subpoly_v10_and_linear_queue_forces_superlinear_carries`, `greedy_bounded_v10_and_linear_queue_forces_log_carries`).** Coupling `NonzeroFlow.queue_digitSum_conservation` with `NzLengthTradeoff` proves `∑_{i < n} nz (a i) ≤ 1 + 9 * (D r).length + 9 * ∑_{i < n} carries (a i) (a (i + 1))`; hence sub-polynomial `v10` and linear queue length force diverging average Kummer carries per step `(∑ carries) / n → ∞` (and bounded `v10` forces explicit logarithmic carry growth).

### 2. Exact prefix-complement bounds, weighted right-branching telescoping series, and minimal-stuck transfer ([StuckTransfer.lean](StuckTransfer.lean))

* **Exact minimal-stuck complement and failed-shift projection (`stSlice_add_A_le`, `stBelow_le_sum_missing`, `failedShiftSlice_le_nine_mul_stSlice`, `failedShiftBelow_le_nine_mul_stBelow`, `density_one_implies_stBelow_vanishing`, `density_one_implies_failedShiftBelow_vanishing`).** For any predicate `P`, `(stSlice P d).card + (prefSet P d).card ≤ 10^d` and `(failedShiftBelow P n).card ≤ 9 * (stBelow P n).card`; hence asymptotic prefix density `1` forces both `stBelow` and `failedShiftBelow` to have vanishing relative density `o(|prefSet P n|)`.
* **Exact right-branching sandwich and weighted telescoping budget (`A_succ_add_R_le`, `A_succ_add_ten_R_ge`, `weighted_R_sum_add_A_le_pow`, `weighted_R_tail_le_A_drop`, `pos_density_bad_R_count_le`, `pos_density_implies_R_vanishing`).** For every prefix-closed `P`, `(prefSet P n).card + ∑ t < n, 10^(n - 1 - t) * (rightDef P t).card ≤ 10^n`. Consequently, **any** positive lower prefix density `10^t ≤ c * |prefSet P t|` bounds the total number of scales violating `M * |rightDef P t| ≤ |prefSet P t|` by `10 * c * M`, forcing `L * |rightDef P n| ≤ |prefSet P n|` for all sufficiently large `n`.
* **Exact one-step zero-ending minimal-stuck transfer (`S0_step_bound`, `rightDef0_le_rightDef`, `S0_vanishing_of_S1_and_R`, `S0_exp_sparse_of_S1_and_R0`).** For every prefix-closed `P` and `t : ℕ`, `(S0 P (t + 1)).card ≤ (S0 P t).card + (S1 P t).card + 9 * t * (rightDef0 P t).card`, transferring both vanishing relative density and `O(9^n)` exponential sparsity from `(S1, rightDef/rightDef0)` to `S0`.

[AuditDigitSumSigBounds.lean](AuditDigitSumSigBounds.lean) checks 16 theorems and [AuditStuckTransfer.lean](AuditStuckTransfer.lean) checks 16 theorems (32 new theorems total). All depend only on `propext`, `Classical.choice`, and `Quot.sound` under Lean 4.33.1 with `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true` (verified cleanly with zero warnings in an independent fresh-directory replay on 30 December 2026).

## Divisibility-regime collapses (`7 ∣ a i`, `9 ∣ a i`, `{3, 7, 9}` `v10` lock), 4-way minimal-stuck equivalence, exact zero-/nine-digit conservation, and two-moment `FullGrowth`

None of the results below prove or refute the permutation conjecture. Four new verified modules (72 theorems total) establish exact digit-0 and digit-9 conservation laws, universal high-column carry localization, degree collapses in `{0, 7}`- and `{0, 9}`-tails, 4-way minimal-stuck/failed-shift equivalence, an `8×` sharper AM-GM quartic queue ceiling, and two-moment `FullGrowth`/word-recurrence laws for OEIS A301743:

### 1. Eventual `7 ∣ a i` (`{0, 7}`-tail) carry collapse and incompatibility laws ([Div7Collapse.lean](Div7Collapse.lean))

* **Zero-carry impossibility and carry-to-`bad7` ceiling (`bad7_eq_sum_digit`, `tail_zero_seven_bad7_le`, `zeroCarries_le_of_tail_zero_seven`, `carries_le_bad7_add_of_tail_zero_seven`, `v10_add_eq_min_of_tail_zero_seven`).** In any common `{0, 7}`-tail past left-index `L`, `7 + 7 = 14` and `7 + 7 + 1 = 15` never produce `0` with outgoing carry (`zeroCarries x y ≤ 2 * (L + 1)`), every carry in the common tail creates a non-`{0, 7}` digit `4` or `5` (`carries x y ≤ bad7 (x + y) + 2 * (L + 1)`), and `v10 (x + y) = min (v10 x) (v10 y)`.
* **One-degree collapse and regime incompatibility (`bad7_queue_conservation`, `div7_zeroCarries_le`, `div7_linear_zeroRun`, `div7_linear_v10`, `div7_quad_len`, `div7_sum_carries_le_queue_bad7`, `div7_sum_nz_le_queue_len`, `div7_linear_queue_forces_bounded_avg_nz_and_poly_v10`, `div7_incompatible_with_subpoly_v10_and_linear_queue`).** Eventual `7 ∣ a i` collapses `maxZeroRun (D (a n))` and `v10 (a n)` from `O(n²)` to linear `O(n)`, collapses `(D (a n)).length` from `O(n³)` to `O(n²)`, caps `∑_{i < n} nz (a i) ≤ 18 * (D r).length + O(n)`, and is unconditionally incompatible with `{sub-polynomial v10 + linear queue length}`.

### 2. Universal carry-start bounds, AM-GM `(1/16) n⁴` queue ceiling, unified `{3, 7, 9}` `v10` lock, eventual `9 ∣ a i` channel collapse, and 4-way stuck equivalence ([Div9AndDualStuck.lean](Div9AndDualStuck.lean))

* **Universal carry-to-`nzDeficit` + `carryStarts` bound and AM-GM quartic queue ceiling (`carries_le_zeroCarries_add_carryContinueOverlap_add_carryStarts`, `carries_le_nzDeficit_add_carryStarts`, `carries_le_nzDeficit_add_freeCarryDeaths_add_carryAbsorbs`, `queue_zeroRun_le_sumZeroRun`, `queue_len_amgm_sum_nz`, `queue_len_le_quartic_sharp`).** Unconditionally for all `x, y : ℕ`, `carries x y ≤ nzDeficit x y + carryStarts x y`. Applying AM-GM to `ZeroCarries.sumZeroRun_add_queue_nz_le` yields `4 * (D r).length ≤ (3 + ∑_{i ∈ Ico 1 n} nz (a i))²` and sharpens the unconditional quartic queue ceiling `8×` to `16 * (D r).length ≤ (n * (n + 1) + 4)²`.
* **Unified `q ∈ {3, 7, 9}` non-increasing `v10` law (`v10_add_nz_le_len`, `v10_add_eq_min_of_tail_div3_7_9`, `v10_add_eq_min_of_tail_div3_7_9_of_nz`, `greedy_div3_7_9_v10_eq_min_of_nz`).** Unconditionally `v10 z + nz z ≤ (D z).length`; for any `q ∈ {3, 7, 9}` under eventual `q ∣ a i`, every late adjacent pair with `nz > L + 1` satisfies `v10 (a i + a (i + 1)) = min (v10 (a i)) (v10 (a (i + 1)))`.
* **Eventual `9 ∣ a i` (`{0, 9}`-tail) exact channel collapse (`bad9_eq_sum_digit`, `tail_zero_nine_bad9_le`, `bad9_queue_conservation`, `noCarryOverlap_le_of_tail_zero_nine`, `carryAbsorbs_le_of_tail_zero_nine`, `carryStarts_add_freeCarryDeaths_le_bad9_of_tail_zero_nine`, `carries_le_nzDeficit_add_bad9_of_tail_zero_nine`, `div9_linear_noCarryOverlap_and_carryAbsorbs`, `div9_sum_carryStarts_freeDeaths_le_queue_bad9`, `div9_sum_carries_le_nzDeficit_add_queue_bad9`).** In `{0, 9}`-tails, `noCarryOverlap` and `carryAbsorbs` collapse to `≤ 2 * (L + 1)`, `carryStarts + freeCarryDeaths ≤ bad9 (x + y) + 2 * (L + 1)`, and cumulative carries lock 1-to-1 to `∑ nzDeficit + bad9 r + O(n)`.
* **Dual `S1` transfer and 4-way minimal-stuck / failed-shift equivalence (`stBelow_eq_S0_add_S1`, `stBelow_le_failedShiftBelow`, `S1_step_bound`, `S0_and_R_vanishing_implies_S1_vanishing`, `stuck_four_way_equivalence`, `S0_and_R_exp9_implies_stBelow_n_mul_exp9`).** Unconditionally `(stBelow P n).card ≤ (failedShiftBelow P n).card ≤ 9 * (stBelow P n).card` and `(S1 P (t + 1)).card ≤ 9 + 9 * (S0 P t).card + 9 * (S1 P t).card + 81 * t * (rightDef P t).card`. Under `P 0`, right-truncation closure, and `(n + 1) * (rightDef P n).card = o(|prefSet P n|)`, all four vanishing notions (`S0`, `S1`, `stBelow`, `failedShiftBelow`) are equivalent via the `18 / 19` geometric contraction.

### 3. Exact zero-digit conservation, universal decimal-length deficit decomposition, and two-moment `FullGrowth` ([ZeroDigitBalance.lean](ZeroDigitBalance.lean))

* **Exact zero-digit and decimal-length deficit decomposition (`z0_add_nz_eq_len`, `z0_eq_sum_digit`, `z0_add_zeroLoss_eq`, `len_add_exact_deficit`, `sharedZeroNoCarry_add_two_freeDeaths_le_zeroLoss`, `min_v10_le_zeroLoss`).** For all `x, y : ℕ`, `z0 (x + y) + zeroLoss x y = z0 x + z0 y + zeroCarries x y`, and adding `ExactFlow.nz_four_term_exact` cancels `zeroCarries` identically to give `(D (x + y)).length + zeroLoss x y + noCarryOverlap x y + carryContinueOverlap x y + carryAbsorbs x y = (D x).length + (D y).length`, with `min (v10 x) (v10 y) ≤ zeroLoss x y`.
* **Exact queue conservation and regime collapses (`z0_queue_conservation`, `exact_z0_balance_law`, `exact_len_balance_law`, `queue_len_add_min_v10_le_sum_len`, `div7_z0_balance_ceiling`, `div9_len_balance_collapse`).** Unconditionally `(D r).length + ∑_{i < n} (zeroLoss + noCarryOverlap + carryContinueOverlap + carryAbsorbs)(a i, a (i+1)) = ∑_{i ∈ Ico 1 n} (D (a i)).length`.
* **Two-moment `FullGrowth`, word recurrence, and Chebyshev-Markov high-`v10` sparsity (`two_moment_implies_fullGrowth`, `two_moment_implies_term_infix_io`, `two_moment_implies_raw_disjunctive`, `v10_second_moment_implies_rare_high_v10`).** Quadratic `∑_{i < M} sigPart (a i) ≤ C1 * M²` and linear `∑_{i < M} v10 (a i) ≤ C2 * M` imply `FullGrowth (Set.range a)`, infinite term-level occurrence of every decimal word, and raw disjunctivity; linear `∑_{i < M} (v10 (a i))² ≤ C * M` implies `(V.filter (10^(Q/R) ∣ ·)).card ≤ Q * R` for all large `k`.

### 4. Exact 9-digit conservation and high-column carry localization ([NineDigitFlow.lean](NineDigitFlow.lean))

* **Exact `9`-digit balance (`n9_eq_sum_digit`, `n9_add_nineLoss_eq`, `nineFrom_le_channels`, `n9_add_le`, `nineCarryZero_le_zeroCarries`, `nineCarryZero_add_two_start_add_cont_le_nineLoss`).** For all `x, y : ℕ`, `n9 (x + y) + nineLoss x y = n9 x + n9 y + nineFromNoCarryOverlap x y + nineFromCarryAbsorb x y`, with `nineCarryZero + 2 * nineNineStart + nineNineCont ≤ nineLoss`.
* **High-column carry localization and `min`-length carry ceiling (`highCarries_le_nineCarryZero`, `highCarries_le_zeroCarries`, `highCarries_le_n9_add`, `carries_le_min_len_add_nineCarryZero`, `carries_le_min_len_add_zeroCarries`).** Every carry at `k ≥ min (D x).length (D y).length` is a `nineCarryZero` ripple (`highCarries x y ≤ nineCarryZero x y ≤ zeroCarries x y`), yielding `carries x y ≤ min (D x).length (D y).length + nineCarryZero x y` universally.
* **Queue conservation and regime bounds (`n9_queue_conservation`, `exact_n9_balance_law`, `greedy_sum_carries_add_queue_nz_le_min_len_add_sum_nz`, `div7_highCarries_le`, `div9_n9_balance_ceiling`).** Unconditionally `nz r + ∑_{i < n} carries (a i) (a (i+1)) ≤ ∑_{i < n} min (D (a i)).length (D (a (i+1))).length + ∑_{i ∈ Ico 1 n} nz (a i)`, eventual `7 ∣ a i` caps `highCarries ≤ 2 * (L + 1)`, and eventual `9 ∣ a i` caps `n9 r + ∑ nineLoss ≤ ∑ n9 + O(n)`.

[AuditDiv7Collapse.lean](AuditDiv7Collapse.lean) checks 14 theorems, [AuditDiv9AndDualStuck.lean](AuditDiv9AndDualStuck.lean) checks 26 theorems, [AuditZeroDigitBalance.lean](AuditZeroDigitBalance.lean) checks 16 theorems, and [AuditNineDigitFlow.lean](AuditNineDigitFlow.lean) checks 16 theorems (72 new theorems total). All depend only on `propext`, `Classical.choice`, and `Quot.sound` under Lean 4.33.1 with `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true` (verified cleanly with zero warnings in an independent fresh-directory replay on 30 December 2026).

## Div3 Exact Bijection, Prefix-Density Permutation Dichotomy, and General Word-Avoidance Collapse (30 December 2026)

Three new verified modules add **64 theorems** without modifying any existing file:

### 1. Eventual `3 ∣ a i` (`{0, 3, 6, 9}`-tail) exact mod-3 carry-run bijection and conservation lock ([Div3Collapse.lean](Div3Collapse.lean))

* **Two-sided exact mod-3 carry-endpoint bijection (`bad3_eq_sum_digit`, `dMod3_1_eq_sum_digit`, `dMod3_2_eq_sum_digit`, `bad3_eq_dMod3_1_add_dMod3_2`, `tail_div3_bad3_le`, `carryStarts_le_dMod3_2_of_tail_div3`, `dMod3_2_le_carryStarts_of_tail_div3`, `carryStarts_le_dMod3_1_of_tail_div3`, `dMod3_1_le_carryStarts_of_tail_div3`, `two_mul_carryStarts_le_bad3_of_tail_div3`, `bad3_le_two_mul_carryStarts_of_tail_div3`, `two_mul_carries_le_two_nzDeficit_add_bad3_of_tail_div3`, `zeroCarryStart_le_of_tail_div3`).** In any common `{0, 3, 6, 9}`-tail past left-index `L`, `digit (x + y) k % 3 = 2` corresponds 1-to-1 with carry starts and `= 1` with carry ends outside the `≤ 2 * (L + 1)` prefix columns, locking `bad3 (x + y)` and `2 * carryStarts x y` to within `2 * (L + 1)` in both directions and bounding `zeroCarryStart ≤ 2 * (L + 1)` and `2 * carries x y ≤ 2 * nzDeficit x y + bad3 (x + y) + 2 * (L + 1)`.
* **Exact `bad3` queue conservation and two-sided `bad3 r ↔ 2 * ∑ carryStarts` lock on A301743 (`bad3_queue_conservation`, `div3_two_mul_sum_carryStarts_le_queue_bad3`, `div3_queue_bad3_le_two_mul_sum_carryStarts`, `div3_two_mul_sum_freeDeaths_add_absorbs_le`, `div3_two_mul_sum_carries_le`, `div3_linear_queue_implies_linear_carryStarts_and_ends`).** Under eventual `3 ∣ a i`, `bad3 r` and `2 * ∑_{i < n} carryStarts (a i) (a (i + 1))` agree to within `O(n)`, so linear queue length forces linear `∑ carryStarts`, `∑ freeCarryDeaths`, and `∑ carryAbsorbs`.

### 2. Width-stratified unweighted stuck transfer, exact density-1 permutation equivalence, and the sharp 0-or-positive missing-prefix dichotomy ([PrefixDensityClosure.lean](PrefixDensityClosure.lean))

* **Width-stratified cumulative stuck transfer and elimination of the `(n + 1)` weight (`failedShiftBelow_eq_windowB`, `S0_step_bound_sum`, `S1_step_bound_sum`, `sum_R_vanishing_of_R_vanishing`, `S0_vanishing_of_S1_and_unweighted_R`, `S1_vanishing_of_S0_and_unweighted_R`, `stuck_four_way_equivalence_unweighted`, `pos_density_stuck_four_way_equivalence`).** Replacing `t * |R t|` by `∑_{d=1}^t |R d|` in the one-step `S0` and `S1` bounds and collapsing `∑_{d=N0}^t |A d| ≤ (9/8) |A t|` removes the `(n + 1)` weight factor completely: under unweighted `R = o(A)` alone (and hence under positive lower prefix density `∃ c, ∀ n, 10^n ≤ c * |A n|` alone), `S0 = o(A) ↔ S1 = o(A) ↔ stBelow = o(A) ↔ failedShiftBelow = o(A)`.
* **Monotone prefix density and eventual growth windows (`prefSet_card_mul_pow_le`, `missing_prefix_fraction_mono`, `pos_upper_density_iff_pos_lower_density`, `single_scale_missing_locks_all_larger`, `not_density_one_iff_eventual_pos_missing_density`, `R_vanishing_implies_eventual_growth_windows`, `pos_density_implies_eventual_growth_windows`, `density_one_implies_pos_density`, `density_one_implies_eventual_growth_windows`).** Prefix density `|A n| / 10^n` is monotone non-increasing, positive upper density equals positive lower density, any single scale with `> 1/L` missing prefixes locks in `> 1/L` missing prefixes at all larger scales, and unweighted `R = o(A)` forces growth windows at every sufficiently large `n`.
* **Exact 3-way permutation equivalence, 0-or-positive dichotomy, and four minimal 2-hypothesis closures (`surjective_of_growth_and_failedShift`, `density_one_prefixes_implies_permutation`, `permutation_implies_all_prefixes_present`, `permutation_iff_density_one_prefixes`, `zero_or_positive_missing_prefix_dichotomy`, `S0_and_unweighted_R_implies_permutation`, `S1_and_unweighted_R_implies_permutation`, `pos_density_and_S0_implies_permutation`, `pos_density_and_S1_implies_permutation`).** On OEIS A301743, surjectivity onto `ℕ+` is equivalent to `∀ n, |A n| = 10^n` and equivalent to asymptotic density `1` of post-seed prefixes. Consequently, either A301743 is a permutation of `ℕ+`, or there exist `L > 0, N` such that strictly more than `10^n / L` prefixes are absent at every width `n ≥ N`. Moreover, each of `(S0 = o(A), R = o(A))`, `(S1 = o(A), R = o(A))`, `(pos prefix density, S0 = o(A))`, and `(pos prefix density, S1 = o(A))` implies the full permutation conjecture.

### 3. General base-10 block-avoidance collapse, positive-density disjunctivity, unbounded `v10`, and universal modular exclusion ([TailWordAvoidance.lean](TailWordAvoidance.lean))

* **Exact block-avoidance zero-density collapse (`ofDigits_inj_of_same_len`, `digits_exact_len_split`, `card_avoid_word_exact_len_le`, `avoid_word_zero_density`, `not_tail_infix_implies_not_rep_infix`, `avoid_tail_word_zero_density`).** For every nonempty base-10 word `w`, exact-length `q * |w| + r` integers avoiding `w` have cardinality at most `10^r * (10^|w| - 1)^q`, forcing asymptotic density `0` even when `w` is avoided only past a fixed left-index `L0`.
* **Positive-density term-level word recurrence and disjunctivity (`pos_density_implies_tail_infix_io`, `pos_density_implies_term_infix_io`, `pos_density_implies_raw_disjunctive`).** For any sequence `a : ℕ → ℕ`, positive lower prefix density alone forces every decimal word `w` to occur in `(D (a i)).drop L0` for infinitely many `i` and forces raw-stream disjunctivity of `digitStr a`.
* **Unbounded `10^r ∣ a i` and universal modular exclusion on OEIS A301743 (`eventual_not_dvd_pow10_forbids_zero_run_tail`, `eventual_not_dvd_pow10_implies_zero_prefix_density`, `pos_density_implies_v10_unbounded`, `eventual_not_dvd_pow10_implies_not_fullGrowth`, `fullGrowth_implies_v10_unbounded`, `eventual_const_mod_forbids_pair_tail`, `eventual_const_mod_implies_zero_prefix_density`, `pos_density_rules_out_eventual_const_mod`, `eventual_const_mod_implies_not_fullGrowth`, `fullGrowth_rules_out_eventual_const_mod`).** Eventual `¬ (10^r ∣ a i)` (for any `r ≥ 1`) or eventual `a i % q = c % q` (for any `q ≥ 2` and any `c`) forbids a finite tail word (`0^r 1`, or one of `[1, 1]`, `[2, 1]`) past `L`, forcing asymptotic prefix density `0` and `¬ FullGrowth (Set.range a)`.

[AuditDiv3Collapse.lean](AuditDiv3Collapse.lean) checks 19 theorems, [AuditPrefixDensityClosure.lean](AuditPrefixDensityClosure.lean) checks 26 theorems, and [AuditTailWordAvoidance.lean](AuditTailWordAvoidance.lean) checks 19 theorems (64 new theorems total). All depend only on `propext`, `Classical.choice`, and `Quot.sound` under Lean 4.33.1 with `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true` (verified cleanly with zero warnings in an independent fresh-directory replay on 30 December 2026).

## Alternating Carry Parity, Prefix-Tree Kraft Equivalence, and Term-Density Dichotomy (30 December 2026)

Three new verified modules add **69 theorems** without modifying any existing file:

### 1. Alternating digit-sum carry-parity laws, high-column carry-ripple localization, and `v10` / `maxNineRun` bridges ([AltSumCarryParity.lean](AltSumCarryParity.lean))

* **Exact even/odd column digit-sum & alternating-sum carry-parity laws (`dsEven_add_dsOdd_eq_digitSum`, `evenCarries_add_oddCarries_eq_carries`, `dsEven_add_carry_eq`, `dsOdd_add_carry_eq`, `altSum_add_eq`, `eleven_dvd_sub_altSum`, `evenCarries_add_evenCarryEnds_eq`, `evenCarries_add_oddCarryStarts_eq`, `altSum_add_eq_carryStarts_ends`, `abs_evenCarries_sub_oddCarries_le_carryStarts`, `abs_altSum_defect_le_eleven_carryStarts`, `carries_le_two_evenCarries_add_carryStarts`, `carries_le_two_oddCarries_add_carryStarts`, `two_mul_carryStarts_le_min_len_add_one`, `two_mul_abs_altSum_defect_le_min_len`).** Proves `dsEven x + dsEven y + oddCarries x y = dsEven (x + y) + 10 * evenCarries x y`, `dsOdd x + dsOdd y + evenCarries x y = dsOdd (x + y) + 10 * oddCarries x y`, `altSum x + altSum y = altSum (x + y) + 11 * ((evenCarries x y : ℤ) - oddCarries x y)`, `11 ∣ (z : ℤ) - altSum z`, exact carry-parity telescoping `evenCarries + evenCarryEnds = oddCarries + evenCarryStarts`, carry-run-length-independent bounds `|(evenCarries : ℤ) - oddCarries| ≤ carryStarts` and `|altSum x + altSum y - altSum (x + y)| ≤ 11 * carryStarts`, and the sharp half-`min`-length bound `2 * carryStarts x y ≤ min (D x).length (D y).length + 1`.
* **High-column carry-ripple contiguity & A301743 bridges (`le_maxNineRun_of_infix`, `highCarries_le_maxZeroRun`, `highCarries_le_max_maxNineRun`, `carries_le_min_len_add_maxZeroRun`, `carries_le_min_len_add_max_maxNineRun`, `greedy_sum_maxZeroRun_le_sup_v10`, `greedy_highCarries_le_sup_v10`, `greedy_bounded_v10_implies_bounded_highCarries`, `div3_sum_abs_altSum_defect_le_queue_bad3`, `pos_density_implies_maxNineRun_unbounded`, `fullGrowth_implies_maxNineRun_unbounded`).** Shows `highCarries x y` forms a single contiguous block of `9`-digits turning into `0`-digits, bounding `highCarries x y ≤ maxZeroRun (D (x + y))` and `≤ max (maxNineRun (D x)) (maxNineRun (D y))`. On A301743, `highCarries (a i) (a (i + 1))` is unconditionally capped by `max 1 (sup_{t < K} v10 (a t))`, bounded `v10` uniformly bounds `highCarries`, eventual `3 ∣ a i` locks cumulative alternating-sum defects by queue `bad3`, and positive prefix density (or `FullGrowth`) forces unbounded `maxNineRun (D (a i))`.

### 2. Prefix-tree branching conservation, Kraft's inequality, unconditional `R n = o(10^n)`, and the summable-deficit density equivalence ([PrefixTreeKraft.lean](PrefixTreeKraft.lean))

* **Exact missing-extension conservation, Kraft's inequality, and unconditional `R = o(10^n)` (`A_succ_add_missingExtSum_eq`, `rightDef_le_missingExtSum`, `missingExtSum_le_ten_mul_rightDef`, `ten_mul_deadLeaves_le_missingExtSum`, `missingExtSum_telescoping_eq`, `kraft_deadLeaves_nat`, `kraft_deadLeaves_rat`, `unconditional_R_bad_count_le`, `unconditional_R_vanishing_pow10`, `unconditional_deadLeaves_vanishing_pow10`).** Proves `|A (n + 1)| + missingExtSum P n = 10 * |A n|`, the exact partition `|A n| + ∑_{t < n} 10^(n - 1 - t) * missingExtSum P t = 10^n`, Kraft's inequality `∑_{t < n} |deadLeaves P t| / 10^t + |A n| / 10^n ≤ 1`, and unconditionally (with zero density assumption) at most `10 * M` scales satisfy `10^t < M * |rightDef P t|`, yielding `|rightDef P t| = o(10^t)` and `|deadLeaves P t| = o(10^t)`.
* **Exact summable-deficit equivalence and A301743 closures (`weierstrass_prod_ge_one_sub_sum`, `density_ratio_ge_one_sub_R_div_A`, `pos_density_implies_sum_R_div_A_le`, `sum_R_div_A_bounded_implies_small_tail`, `small_tail_R_div_A_implies_pos_density`, `pos_density_iff_sum_R_div_A_bounded`, `pos_density_iff_sum_missingExt_div_A_bounded`, `pos_density_iff_small_tail_R_div_A`, `a301743_unconditional_R_vanishing_pow10`, `summable_R_implies_disjunctive_and_unbounded_runs`, `summable_R_and_S0_implies_permutation`, `summable_R_and_S1_implies_permutation`).** Establishes the exact equivalence between positive lower prefix density, uniformly bounded partial sums `∑ |R t| / |A t| ≤ M`, uniformly bounded `∑ missingExtSum P t / |A t| ≤ M`, and eventual tail sum `≤ 1/2`, with full disjunctivity, unbounded runs, modular non-constancy, and permutation closures on A301743.

### 3. Guarded nonzero-extension term exposure, unconditional term-vs-prefix density equality, and the sharp 0-or-positive missing-term cone dichotomy ([TermDensityDichotomy.lean](TermDensityDichotomy.lean))

* **Guarded nonzero-extension exposure & missing-term cone obstruction (`guarded_nz_ext_implies_mem_range`, `missing_term_forbids_nz_ext`, `missing_term_forbids_cone_prefix`, `missing_term_forbids_cone_range`, `missing_term_forces_pos_missing_density`).** On OEIS A301743, any `x > 0` having any nonzero right extension `10 * x + d` (`1 ≤ d < 10`) in `postSeedPref a` MUST already appear in `Set.range a`. Consequently, omitting even a single positive integer `m > 0` eliminates the entire decimal cone of `9 * 10^(n - (D m).length - 1)` integers in `[0, 10^n)` at every scale `n ≥ (D m).length + 3`, locking `9 * 10^n ≤ 10^((D m).length + 1) * (10^n - |termsBelow a n|)`.
* **Unconditional `noNzExt` Kraft bound & `o(10^n)` term-vs-prefix gap (`nine_mul_noNzExt_le_missingExtSum`, `kraft_noNzExt_nat`, `unconditional_noNzExt_vanishing_pow10`, `termsBelow_le_prefSet_add_seed`, `prefSet_le_termsBelow_add_noNzExt_add_one`, `term_prefix_gap_vanishing`).** Proves `|(termsBelow a n).card - (prefSet (postSeedPref a) n).card| = o(10^n)` completely unconditionally on OEIS A301743.
* **Sharp 0-or-positive missing-term dichotomy & upper-density equivalences (`pos_upper_term_density_iff_pos_lower_prefix_density`, `pos_lower_term_density_iff_pos_lower_prefix_density`, `pos_upper_term_density_iff_pos_lower_term_density`, `pos_upper_term_density_iff_sum_R_div_A_bounded`, `upper_term_density_one_implies_permutation`, `permutation_iff_term_density_one`, `zero_or_positive_missing_term_dichotomy`, `pos_upper_term_density_implies_disjunctive_and_runs`, `pos_upper_term_density_and_S0_implies_permutation`, `pos_upper_term_density_and_S1_implies_permutation`).** Establishes that positive upper term density along `10^n` ↔ positive lower term density ↔ positive lower prefix density ↔ summable `|R n| / |A n|`; that upper term density `1` along `10^n` is already equivalent to A301743 being a permutation of `ℕ+`; and that either `|termsBelow a n| = 10^n - 1` for all `n ≥ 1`, or an explicit omitted integer `m > 0` forces positive missing-term density `≥ 9 / 10^((D m).length + 1)` at every scale `n ≥ (D m).length + 3`.

[AuditAltSumCarryParity.lean](AuditAltSumCarryParity.lean) checks 26 theorems, [AuditPrefixTreeKraft.lean](AuditPrefixTreeKraft.lean) checks 22 theorems, and [AuditTermDensityDichotomy.lean](AuditTermDensityDichotomy.lean) checks 21 theorems (69 new theorems total). All depend only on `propext`, `Classical.choice`, and `Quot.sound` under Lean 4.33.1 with `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true` (verified cleanly with zero warnings in an independent fresh-directory replay on 30 December 2026).
