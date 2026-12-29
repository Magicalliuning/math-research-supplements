# Arbitrary suffixes on the greedy orbit of A303462

Liuning Peng (Magicalliuning), 29 December 2026. OpenAI Codex (GPT-6) developed the argument and Lean code with the author's direction. This is an author-side Lean check. No independent review or priority claim is implied.

For every finite decimal string, including strings with leading zeros, arbitrarily late **single terms** of [OEIS A303462](https://oeis.org/A303462) end with that string. See `Suffix303.every_suffix`. The permutation question [R1.H2](https://lefttosolve.com/p/oeis-a303462.R1.H2) remains open here. A long left context can remain before any prescribed suffix.

## Argument

Use zero-based digit indices and let L be the total length before the current term. Its even absolute positions copy consecutive digits of the earlier tape. The one-step extension construction gives an upper bound of L+1 digits for the chosen term. Truncating strictly before its end to an odd absolute endpoint therefore leaves all forced digits available in the old tape.

In `lift` we keep the forced digits and prescribe arbitrary free digits over a block inside the term, starting at an odd position and ending at an even one. We choose a legal leading digit. The resulting shorter number fits and is strictly smaller, so greed forces it into the **earlier** inventory. The block is now a suffix. Its earlier occurrence can have either start parity.

The lemma `grids` constructs arbitrarily late repetitions of any finite pattern at a spacing fixed by its length. Induct on the length, prescribing the odd relative offsets on a grid at half scale. Take two distant copies of that grid. Term lengths tend to infinity, so one copy has room on both sides inside a projected chunk. Lift that copy and fill the remaining offsets. The grid spacing doubles. The left margin makes the resulting location arbitrarily late. One more lift with a prescribed ending gives the suffix theorem. This proof needs no normality estimate.

## Sources and verification

The statement by Sudharsan Rajendiran, [R1](https://github.com/lefttosolve2/open-math-agents/pull/146663) by @perturbedmuffin and [H1](https://github.com/lefttosolve2/open-math-agents/pull/196406) come from [this revision](https://github.com/lefttosolve2/open-math-agents/tree/8801a801e62d83169d87051b9b64e03da7dc8434). H1 credits @RGerhardt-Pressmind. The [board notes by @Ho2ru](https://lefttosolve.com/api/desk/board?problem=oeis-a303462&since=2662933) numbered 2662934, 2662943, 2662947, 2662958, 2662963, 2663208 and 2663211 supply the local criterion and projection lemmas. The bound in `cap` extracts the length in that construction. The new work starts with the suffix lift. The grid conclusion alone is also implied by the informal normality argument on that board.

Run in a fresh copy with Lean 4.33.1, Mathlib and its dependencies on LEAN_PATH. The preparation script downloads the public dependencies, concatenates their modules, changes the conjecture declaration to its proposition, adjusts names and checks the generated file's SHA-256 before writing it. The conjecture supplies no proof.

```sh
python3 prepare.py
mkdir out
export LEAN_PATH="$PWD/out:$LEAN_PATH"
for f in Prior Lift Suffix; do
  lean -j1 -R . -o "out/$f.olean" "$f.lean" || exit 1
done
```

The clean build reported only `propext`, `Classical.choice` and `Quot.sound` for `lift`, `grids` and `every_suffix`.

## Reduction to changing one leading digit

Write a term as x = b·10^k + r, with b a single nonzero digit and 0 < r < 10^k. Consider the following local requirement. Some term y < x has the same remainder r modulo 10^k. Its index may be later. It may simply have a smaller leading digit, and it need not equal r.

In `Residue.lean`, every residue modulo every power of ten occurs arbitrarily late. Given a positive m, take d with m < 10^d. Choose the **least value** among all terms congruent to m modulo 10^d. If it is at least 10^d, the local requirement decreases it at a scale k ≥ d, preserving its residue modulo 10^d. This contradicts minimality. The converse uses y = r. Thus the requirement is equivalent to R1.H2 on the actual orbit.

The two conditions are separate even for infinite sets. All positive integers above nine meet every residue class but fail the local requirement at 11. The powers of ten meet the requirement vacuously and miss residue 2 modulo 10. The local requirement remains unproved for A303462.

Continue the commands above with `Residue` and `Connect` in that order. The latter contains the reduction and its application to the unconditional suffix theorem, with the same three axioms. `Descent.lean` is the standalone version of the reduction for the Open Math Agents parent module. It was also compiled separately with the same audit.

## Projected starts in families of digit strings

Compile `Growth` after `Suffix`. The theorem `Suffix303.projected` works for any nonempty family of one-sided decimal strings closed under shifts, provided each member f has a member g with g(2j+1) = f(j) for every j. For any prescribed length h and lower bound B, some term index k ≥ B (zero-based) has a matching length-h prefix from the family at ceil(L/2), where L counts the digits before this term. The member can depend on k. No finiteness, periodicity or asymptotic frequency hypothesis is needed.

The periodic case was argued informally by @Ho2ru in [parent note 2663211](https://lefttosolve.com/api/desk/board?problem=oeis-a303462&since=2663210). The proof here instead uses finite inventory growth. If every such head misses, a matching block of length 2c+d with c fixed contains a large subinterval in a single projected chunk. Its binary free fillings yield at least 2^d earlier terms. An inverse decimation of the shifted ray gives a new match of length 2c+2d with endpoint at most twice the original endpoint. Iteration contradicts the inventory bound. A seed of any required length comes from `every_suffix`.

## A quadratic bound on the left context

For every positive t and every string of t decimal digits, zeros allowed, the following statements hold.

* `near` finds it within 10t² positions of arbitrarily late projected starts.
* `near_term` finds it in arbitrarily late individual terms with at most 20t² digits to its left.
* `short_suffix` finds it as a suffix with at most 20⌈t/2⌉² + 1 digits before it. This bounds the length of a witness, with no bound on when it first occurs.

Compile `Marker` after `Growth`, then `Near`. The key device is a periodic digit string fixed by doubling and containing a prescribed word. Let A be the first power of two strictly above t, say A = 2^b, and use period P = 2A² − 1. The t residues starting at A belong to distinct orbits of multiplication by two modulo P. Indeed the order divides 2b+1, so a collision of distinct residues would give one going to the other in at most b positive steps. In those steps the representative is at least 2A and still strictly below P. Assign the desired digits to these orbits, then apply the family theorem to all shifts. Lifting the marked interval gives the corresponding bounds within single terms. The start parity is uncontrolled and the offset need not vanish.

## Counting previous completions by actual start parity

Compile `Rows` after `Growth`. At the cut before term k+1 choose any shorter length r with a legal next boundary. Use the longer term's digit at offset r as the guard when that offset is forced. Let R consist of the earlier terms with exactly r digits that began at the same absolute parity and agree on the forced digits. Count each at the parity where it actually occurred.

If a positive d-digit m is missing, then for **every** such truncation with r ≥ d+1 the following inequality holds.

    |R| ≥ 10^floor((r-d-1)/2).

Indeed prescribe the missing word on all free offsets up to d−1 and a nonzero guard at offset d if it is free. Every completion is smaller than the current term and had to occur earlier. An occurrence with the opposite parity would make m itself fit at that earlier cut, contradicting greed. The remaining free digits give the lower bound. The proof includes the guard case where the tested length equals the length of the preceding tape.

Consequently `sparse_suffices` proves the original bijection if for every b there exists just one legal truncation with r ≥ 2b and |R|·10^b < 10^floor(r/2). This is a sufficient condition. Its validity for all b is unknown here.

## An equivalent local transfer property

Compile `Trim` after `Near` and `Rows`. Fix any one nonzero digit c. For c = 1 consider these three operations at the beginning of a term, retaining the rest of the word.

| Start | New start | Condition |
|---|---|---|
| 1d | d | d is nonzero |
| d1 | 1 | d is nonzero |
| 101 | 1 | remove the first two digits |

For any fixed width t and lower index bound B, there should be a K such that for every term with zero-based index at least K, any applicable operation leaving at least t digits gives an initial t-digit block that also begins some term of index at least B. The copying term need not be later than the source. `transfer_iff` proves that this property is equivalent to the permutation statement. The transfer property itself is open here.

To see why only these operations are needed, mark an arbitrary pattern with a leading 1. The quadratic bound puts it at bounded offset in arbitrarily late terms. At positive offset, rewrite the free digits strictly before the mark to 1. This is justified by truncating a suitably long term and invoking greed. If the second digit is nonzero, the first two digits contain a 1 and a one-step deletion works. If the second digit is zero, it was forced. The first and third digits are then both 1, using the mark itself if necessary. The two-step deletion works. Each transfer reduces the offset, preserving the entire marked pattern. Finally remove its initial 1 and use a nonzero guard after the target. For the converse, extend any requested nonzero-leading block to a number longer than the entire tape through B.

## Why changing only the marker family cannot remove the offset

Compile `LimitMarker` after `Growth`. Let t = 2q with q a power of two at least 2. If every ray in a family satisfying the hypotheses of `projected` must contain the alternating length-t word 1212… at offset at most H, then H > t²/2 − t. Thus quadratic order is necessary for the strategy that demands a copy near the start of **every ray** in the chosen family.

By shift closure a member can be made to start with the alternating word. After log₂(q) inverse decimations the digits at positions q−1, 2q−1, …, 2q²−1 alternate. Any length-2q window within the first 2q² positions would have to agree at two successive marked positions if it alternated, since q is even. Their digits differ. The bound applies to the certificate method only. It gives no lower bound on how close real cuts of A303462 can come to a chosen word.

## A counterexample would require both endpoint parities

Compile `BothEnds` after `Rows`. If the permutation conjecture fails, every prescribed decimal suffix occurs in arbitrarily late individual terms **at each of the two parities of the cut after the term**. In particular every finite word must occur immediately before arbitrarily late projected heads for each specified parity of the original cut. A single eventual exclusion on the backward side would suffice to prove surjectivity.

For a missing m, copy a desired block just before a nonzero guard in a long term, leaving more than the length of m on the left. Assign the free leading positions using m and its guard as in `locked`. The truncated number must have appeared at the same parity, preserving the parity of the new endpoint. Use `every_suffix` to put two guarded copies at odd separation in a long suffix, then choose the appropriate one. To obtain the backward projected statement, duplicate each target digit before applying the suffix result and use D(2i) = D(i).

The conditional statements `both_ends` and `backward` do not give a forward window starting at a cut. The compiler reported only the same three axioms.

## Least representatives with long zero tails

Compile `Least` after `Trim`. In a counterexample, for every sufficiently large c and **every** z ≥ 0, the sequence must contain a term with the following properties. Here s counts the digits strictly before a suffix of length c+z.

* The suffix consists of a c-digit block starting with a nonzero digit and ending in 1, followed by z zeros.
* The prefix has length 1 ≤ s ≤ 20⌈(c+z)/2⌉² + 1. At each free position in this prefix the digit is 0, except that a free leading digit is 1. Free means odd absolute position at this occurrence.
* No smaller term has the same suffix. Both earlier and later terms count.

For the proof, extend a missing word to c digits with ones, then append the zeros. This number is still missing since the digit after the original word is a nonzero guard. Take the least value among the terms with this suffix. The quadratic length bound follows from `short_suffix`. Changing any of the free digits in the preceding context to its smallest legal value preserves feasibility. A strict decrease would have to occur earlier and contradict minimality. The proof of `strict_cap` justifies keeping the end guard fixed.

In particular, `sparse_descent_iff` is the following equivalent test for surjectivity. For arbitrarily large c, choose **one** z ≥ 10^c. For those c,z, every term of the first two forms above (zero-based index at least 3) must have a smaller term retaining the last c+z digits. The replacement may change the entire preceding context. This test is unproved. Although the specified shapes give finitely many candidate values for each fixed pair, there is no index bound here for deciding their appearance.

## One fixed context for all repetitions

Compile `Stable` after `Least`. Suppose m with d decimal digits is absent. There is a nonempty word V beginning with the digits of m followed by 1, and a single positive integer u with at most 20(d+1)² digits, such that for **every** n ≥ 1 the numeral obtained by concatenating u and n copies of V occurs. The same u is the least left context at each n, where the empty context has value zero. In particular no pure power of V occurs.

The proof does more than extract a subsequence. Prescribe the first d+1 digits and embed the odd offsets in a fixed periodic ray using the doubling construction. The projected-start theorem and the suffix lift give a uniform bound on context length, valid for every even width and all the remaining free digits. Among extensions of widths divisible by twice the ray period, take one with as few possible bounded contexts as possible. Any longer such extension with a nonzero digit immediately after the selected word can only lose contexts, by guarded truncation. Minimality forces its context set to stay exactly the same. Repeating the selected word is one such extension.

In `constant_obstruction` the context length cutoff S can be set to any value at least 20(d+1)². Even when the later copies are altered arbitrarily at the even relative offsets after the first copy, with the first added digit kept nonzero, the context set up to S digits stays fixed. The statement does not assume that these occurrences have the same absolute start parity.

## An equivalent criterion using affine iterations

Compile `Powers` after `Stable`. For a positive integer b of r digits put T(x) = 10^r x + b. Start from 0 < u < b. Suppose the entire orbit u, T(u), T²(u), … occurs as a subsequence of A303462 in that order. The following single descent requirement for all such orbits is equivalent to the permutation conjecture.

* At **one** positive depth n, some y with 0 ≤ y < u has Tⁿ(y) in the image. No timing restriction is imposed on this occurrence.

In fact, by `affine_obstruction`, any omitted m would force a fixed positive u and arbitrarily long b starting with m followed by 1 for which the requirement fails at **every** depth. To see the order constraint, each new block starts with a nonzero digit. Removing it therefore gives a shorter admissible prefix. Greed puts that shorter nonempty number earlier in the orbit. The reverse implication of the criterion uses y = 0, n = 1.

The unresolved part is obtaining the smaller starter on such orbits. The two new modules use only the three axioms listed above in the author-side checks.

## Formal split using only the parent module

`Affine.lean` is the standalone Open Math Agents reduction for R1.H2.R3. To replay it and its application in the supplement, compile `Branches` after `Powers`. The latter application file includes the same reduction with its import changed to the local context.

1. For any prescribed m there is a decimal block beginning with m followed by a positive numeral z, and a fixed starter u (possibly zero), such that appending this block to u any positive number of times gives a term. This is `branch_step`.
2. On a positive ordered orbit started below the block, some smaller starter succeeds at a positive depth. This is still open.
3. Removing an appended positive numeral from a term leaves an earlier term if the remaining prefix is nonempty. This is `trim_step`.

The split uses no minimum in step 1. Its proof of sufficiency minimizes the starter supporting all positive depths. For each smaller starter, some depth fails and then all greater depths fail by step 3. Choose a common cutoff beyond these finitely many failures and group at least that many copies of the block together. If the minimum starter were positive, step 2 on this grouped orbit would contradict the cutoff. Step 3 then produces m. The checked equivalence `remaining` uses the two proved steps. No platform acceptance of a step is implied.

## Arbitrary strings of ten consecutive blocks

Compile `Ten` after `Powers`. For b a positive multiple of ten, take the ten ordinary decimal blocks b, b+1, …, b+9. They have the same length. Write node(b,u,D) for the number obtained by starting with u and appending the blocks chosen by a finite list D of digits. When u is zero the initial string is empty.

The following test is equivalent to surjectivity (`ten_iff`). For any 0 < u < b as above, suppose **every nonempty finite list** D gives a term node(b,u,D). Then for some nonempty list D and some 0 ≤ y < u, node(b,y,D) is a term. Only one list has to work. The conclusion is still open.

More precisely, if m is missing and has d digits, `ten_obstruction` gives a fixed u with 0 < u < 10^(20(d+1)²+1). For arbitrarily large block widths there would be a b > u divisible by ten for which this u is the least possible starter for every nonempty list simultaneously, including arbitrary mixtures of different blocks. No reversal of the list is intended. For example, b = 230, u = 5 and D = [2,8] give 5232238.

To allow consecutive units, shift the lifted word by one place into its left context. The repeated prescription is now on the **even** relative offsets. A whole number of periods ends just before a nonzero guard, so the unit digit is free. Minimize the number of bounded contexts over the admissible extensions as in the preceding stabilization argument. Choose a sufficiently long whole-period extension, sharing the seed, and vary its last digit. Any concatenation still agrees with the prescribed even positions since each block length is a multiple of twice the period. It has exactly the same bounded contexts. No assumption is made on the actual start parity of the earlier copies.

## Which parity owns the ten blocks?

Compile `Siblings` after `Ten`. Theorem `timing_obstruction` separates two possibilities for a counterexample. A fixed positive starter u, with the same bound as in `ten_obstruction`, would have one of the following properties.

* There is a fixed seed beginning with the omitted word and a digit 1. For **every** nonempty continuation beginning with a nonzero digit, u is the least starter for the seed followed by that continuation.
* There are arbitrarily wide decades of blocks as in `ten_obstruction` whose nonempty nodes are all aligned. The digit just after u is at an even absolute position and the cut at the end is even. After any string of parent blocks the ten children occur in increasing order of their units, possibly with intervening terms.

Indeed, if some guarded extension is absent after u, keep its odd relative digits and put a nonzero guard after it. Any longer occurrence with the wrong alignment would force those digits. Truncating and completing its free positions would recover the absent extension, contradicting greed. These constraints can be imposed on the free part of the stable seed construction. At an even endpoint the final digit is free and decreasing it preserves the guard. This proves the order assertion for actual indices. Neither alternative has been excluded.

Compile `Rank` after `Siblings`. In the aligned alternative the ordering extends to **all nonempty nodes**. If one has smaller numerical value than another, its term index is smaller, even for different parents or different depths. At the cut of the larger node, all forced offsets match. For a shorter node the next forced digit is the nonzero first digit of the next block. For equal lengths both candidates share the same guard. The ordering is among the nodes only. Other terms may intervene.

## Information retained at actual cuts

Compile `TraceCheck` after `Prior`. The first 78 [OEIS table entries](https://oeis.org/A303462/b303462.txt) are candidate data. Lean checks every greedy choice from the empty list, including the first four, by kernel reduction of explicit decidable predicates and proves equality with `terms 78`. No table entry is an assumption.

* After 35 and 43 terms the least unused value is 14 and the projected window starts with 112. The start parities are odd and even. The value 14 fails the first window and fits the second. The next terms are 41 and 14.
* After 63 and 77 terms the start is odd, the window starts with 31416 and the least unused value is 25. The value 73 is unused and fits both times, but the next terms are 43 and 73. Retaining the parity and the least unused value still loses the smaller eligible inventory.
* After five terms, 2 fits at an even start but it already occurred at an odd start. The sixth term is 210.

The diagnostic was motivated by the information-recovery requirement in the [OpenAI protocol definitions](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Protocol.lean). We test whether identical summaries force identical decisions. No entropy inequality or arithmetic cohomology theorem is used or imported.

## Shared finite budgets at legal opportunities

Compile `Budget` after `Powers`. For a positive target m at a slot with preceding tape length greater than its digit length, two fixed sets suffice to describe every smaller candidate. At parity p the set consists of all positive x < m agreeing with m at forced offsets. If x is shorter and its next position is forced, the next digit of m must be nonzero. Equal widths inherit the slot guard. The two sets intersect **exactly** in the proper prefixes of m with a nonzero following digit.

The next choice is m precisely when it has not been used and the whole relevant set has been used. Every miss on a fresh target strictly decreases the unused union for any collection of parities containing the actual one. A batch of legal opportunities larger than this union at the initial cut forces a hit by the end of the batch, even allowing hits before it. This is a sufficient test on finite data. It does not assert that enough opportunities occur.

The finite selection lemma `WindowBudget.force` needs injectivity, irreversible use of competitors and the local alternatives on the selected cuts. For comparison, the [guarded prefix rule of A301743](https://github.com/Magicalliuning/math-research-supplements/blob/main/increments/sum301/Window.lean) also permits an earlier term to be deduced from an appropriate longer word. The digit matching and the two parity lists in the application here are specific to A303462. No assertion about the availability of A301743 slots is imported.

## One budget for several targets and different branches

Compile `Batch` after `Ten` and `Budget`, `CrossTrace` after `TraceCheck` and `Budget`, then `BatchTrace`. At each selected cut designate one fitting target. Different cuts may use different targets. Remove initially used values and all targets from their smaller competitor sets. If the union has fewer elements than the number of selected cuts, some target must have appeared by the end. For otherwise the chosen competitors give an injection into this union. This applies across different levels and different smaller starters of the ten-block tree. The theorem `finite_test_suffices` requires such certificates for the specified trees. It does not establish their existence.

Two actual-orbit tests were proved in Lean.

* With the inventory fixed at 12 terms, target 41 fits at the cut after 14 and target 50 fits after 20. Their respective unused competitor sets are **both {40}**, at opposite parities. Each single budget allows one miss. Together they imply that 41 or 50 occurs by term 21. The deduction `pair_test` does not assume the choices at the selected cuts. The window premises are checked separately using the verified orbit.
* For 73 at odd starts the unfinished set is {43,63} after 63 terms. Term 64 consumes 43. Term 68 consumes 63 at an even start where 73 does not fit. The set is empty when the same odd window recurs after 77 terms, and term 78 is 73.

## Certificates without observing future cuts

Compile `Frozen` after `Batch`, then `FrozenTrace` with `TraceCheck` available. The input consists of the first B terms, a target family T and a finite set R of possible smaller selections. All calculations use the same initial inventory and digit tape. Write L for its length.

For every subset S of R, test the candidate position L plus the sum of the digit lengths of S. At that position exhibit an initially unused target m that fits, with every smaller initially unused fitting number in T or R. The test requires the digit length of m to be smaller than the position, and the position plus that length to be strictly less than 2L. This keeps every forced slot and guard on the known tape. For blockers of one common width w, it suffices to test the |R|+1 positions L+iw.

If a target has not appeared, each step consumes a distinct member of R and advances by exactly its width. After |R|+1 steps this is impossible. This is `frozen_hit`. The sufficient condition `frozen_forest` applies the certificate to the smaller starters of the ten-block trees. The missing general step is producing such certificates, or otherwise proving descent.

Two kernel-checked forecasts use no later cuts or later terms as inputs.

| Initial terms | Initial tape length | R | Positions checked | Targets in order | Forced conclusion |
|---|---:|---|---|---|---|
| 52 | 107 | {103} | 107, 110 | 104, 113 | 104 or 113 occurs at index 53 or 54 |
| 96 | 217 | {131,132} | 217, 220, 223 | 133, 141, 133 | 133 or 141 occurs at an index from 97 to 99 |

The finite certificates are sufficient implications. They do not amount to an assumption of infinite recurrence. The examples were selected by inspecting finite data, then independently proved from the indicated starting prefixes by Lean.

## Average descent and a transfer from A301743

For n ≥ 0 let A(n) be the set of attained values below 10^n, with zero added as the empty word. If a positive x in this set has d+1 digits, call it stuck when x mod 10^d is nonzero and **no** smaller attained value has that same remainder. Count values, independently of when they occur.

The theorem `average_iff` proves an equivalent criterion for A303462. It suffices that the proportion of stuck values in A(n) tend to zero. Thus any counterexample would have a positive proportion of stuck values at infinitely many cutoffs. The proportion is not proved to vanish. Using only a finite initial orbit to label values as stuck would be invalid because a smaller representative might occur later.

The argument has three steps.

1. For every odd q ≥ 3, `size_bound` proves 10^(2q) ≤ 300q² · |A(2q)|. Encode a q-digit word and another q−1 digits in an actual earlier term. Apply `projected` to shifts and affine permutations of the first word modulo q. Oddness makes two invertible on the indices. Insert the other word in the free places. Recover both words using the emitted term, the offset, two affine parameters and one lost digit. The term has at most 2q digits. The periodic counting idea is due to [@Ho2ru](https://lefttosolve.com/api/desk/board?problem=oeis-a303462&since=2663210). The displayed bound is weaker than the later informal frequency estimate on that board. It has a direct Lean proof here.
2. For every width k > 0, `growth` finds arbitrarily large n with |A(n+k)| > (10^k − 1/2) · |A(n)|. A permanent upper bound by this factor would contradict step 1 by exponential decay.
3. A failed deletion of one leading digit maps to the least attained value with that suffix. This value is stuck, and the original leading digit suffices to recover the source. Consequently there are at most ten failed deletions per stuck value. Now the [general leading-block lemma for A301743](https://github.com/Magicalliuning/math-research-supplements/blob/6b10770793119f82409b88dcd109af561cb66c5a/increments/sum301/Window.lean) applies with the growth premise proved here. It gives an attained value starting with any prescribed m followed by 1. Guarded truncation then gives m.

For a fresh replay, compile `Size` after `Powers`, then `High`. Run `python3 prepare_window.py` once and compile the generated `WindowHelper`, then `Average`. The script checks the pinned source hash and extracts only the three generic counting lemmas by Liuning Peng with OpenAI Codex, changing the import and namespace. No conjecture or sequence-specific implication about A301743 is assumed.

## A logarithmic exceptional set in a counterexample

Compile `PrefixCounts` after `Average`, then `LogWindows`. Theorem `log_limit` strengthens the preceding result from infinitely many large failure proportions to a bound on the number of exceptions.

Suppose m is missing and write k for the number of digits of 10m+1. Let F(n) count the stuck values in A(n). Define

    C(k) = 10 · (2·10^k + 1) · k · 10^k
    Q(k,N) = #{0 ≤ n < N : C(k) · F(n) ≤ |A(n)|}.

Then for every N,

    Q(k,N) < (k+1) · 10^(k+1) · (1 + floor(log₂(300 · (2N+3)²))).

Thus at all but O_m(log N) widths below N, the fraction of stuck values exceeds 1/C(k). The width parameter k depends on the missing integer, and the constants are large. Conversely, for each k ≥ 2 it suffices to cross the displayed bound at **one** N, which may depend on k. Such a crossing would cover all positive m having that k. This test concerns the full image at a numerical cutoff, not an estimate from observed initial terms.

For the proof, let P(n) count ordinary decimal prefixes of size below 10^n, including zero. Then P(n+1) ≤ P(n) + 9|A(n)|. Each zero extension costs at most a prefix, and every nonzero extension requires an actual parent by guarded truncation. If m is omitted and n+k is counted by Q, the missing-block inequality bounds |A(n+k)| by (10^k−1/2)|A(n)|. These estimates give

    P(n+k+1) + P(n) ≤ 10^(k+1) · P(n).

Overlapping intervals cost a factor k+1. Each 10^(k+1) disjoint losses forces a factor of two decrease in the normalized prefix count. This is incompatible with more than logarithmically many such losses because of the unconditional polynomial lower bound on |A(2q)| for odd q.

## Consecutive integers that all fail descent

Compile `Propagation`, `Descendants`, and `Thick` in that order after `LogWindows`. The conclusion concerns consecutive **values**, regardless of how far apart their indices may be.

If even one positive integer is omitted, then for every h ≥ 0 there is an attained and stuck x such that all numbers

    10^(h+1) · x + w,    10^h ≤ w < 10^(h+1),

occur and are themselves stuck. This gives an aligned interval of 9·10^h consecutive failures. Thus `bounded_run_iff` reduces surjectivity to a single uniform bound on the lengths of such runs. No such bound is proved here.

### Propagation

If a right extension begins with a nonzero digit, a smaller representative for the extension has to end in exactly the same appended digits. Remove them by guarded truncation. The result is a smaller representative for the original lower digits, a contradiction. The term with the appended digits must still be shown to occur.

### Counting complete extensions

Let P(n) count ordinary prefixes below 10^n, with zero included. Let I(n,t) count these prefixes for which at least one of the 10^t possible t-digit continuations, padded with leading zeros when necessary, fails to give an attained value (zero is allowed in this count). Distinct incomplete prefixes cost distinct slots, so

    P(n+t+1) + 9 I(n,t) ≤ 10^(t+1) P(n).

The argument uses P(n+t+1) ≤ P(n+t) + 9 |A(n+t)|, together with the ordinary prefix bound and the missing slots at width n+t. The logarithms of 10^n/P(n) telescope. The unconditional `total_incomplete` bounds the sum of I(n,t)/P(n) for n < N by

    10^(t+1) (t+1) log(300 (2(N+t)+3)^2) / 9.

In a counterexample, with k and C(k) as above, `root_bound` shows that for any fixed t, at all but O_{k,t}(log N) widths below N there are more than P(n)/(4 C(k)) stuck values below 10^n with **all** t-digit continuations attained. Use t = h+1 and propagate along the continuations with nonzero first digit. This proves the interval assertion without guessing a distribution for the chosen cuts.

## Only one suffix class per growing scale is needed

Compile `Scale` and `Slice` after `Thick`. The cutoff in this result is a **number of decimal digits**.

    S(h) = (h+2)^3 · 10^h
    H(h) = S(h) + h + 1

The theorem `one_class_iff` gives the following criterion. For arbitrarily large h, choose **one** modulus q ≤ 9·10^h and **one** residue r < q. It suffices to show that no attained x with

    10^(h+1) ≤ x < 10^H(h),    x ≡ r (mod q)

is stuck. Both q and r may change with h. For example one may always use q = 10^h, r = 0, which tests only terms ending in at least h zeros. This sufficient test has not been proved for those terms.

The proof is simultaneous across residue classes. If m is omitted, let k be the number of digits in 10m+1. With C(k) from the logarithmic bound, set

    R(k) = 119 · 10^(k+1) · (k+1) + 11200 · (2 + 4C(k)).

For **every** h ≥ 2R(k), apply the explicit estimate on incomplete roots at the power of two just below or equal to S(h). At least one complete stuck root has fewer than S(h) digits. Its 9·10^h consecutive guarded extensions are stuck and attained within the stated numerical range. They hit every residue class for all these moduli, contradicting even one passing test. The constants are crude and the theorem gives no bound on the time of first appearance.

## A test using only finitely many observed values

Compile `Bands` after `Average`. This argument works for the first B terms, with 0 adjoined, as well as for the full image. Call either set S. Write A(n) for the number of elements of S below 10^n and F(n,k) for the number of failures of one-leading-digit descent **relative to S** in [10^n,10^(n+k)). A finite failure can disappear when more terms arrive.

For every k ≥ 2 and n ≥ 0 the inequality

    (10^k − 9) · (A(n) + F(n,k)) < A(n+k)

certifies that every integer from 1 to 10^(k−1)−1 belongs to S. For a finite snapshot this includes the assertion that its index is at most B. `snapshot_iff` proves that the existence of one such finite pair B,n for each k ≥ 2 is equivalent to H2. The proof does not produce those pairs uniformly.

The reason is a count of distinct residues modulo 10^n among the values below 10^(n+k). For any residue absent below 10^n, its least present representative fails descent within these k lengths. Different residues pay different failures. If m is missing, each residue loses nine quotient slots, 10m+1 through 10m+9, by guarded truncation. This gives the displayed test without counting shorter failures or multiplying their number by a factor k.

The finite argument applies to any set containing zero and closed under guarded truncation. On the full image, the independently proved growth windows give a further consequence. If m is missing and 10m+10 ≤ 10^k, then for arbitrarily large n,

    8 · A(n+k) < 10^(2k) · F(n,k).

These failures are all in the indicated band. No assertion about permanent failures is inferred from a finite sample.

## The timing of first attempts at descent

Compile `Arrival` after `Thick`. Also compile `ArrivalTrace` with `TraceCheck` and `Arrival` available. Here an **arrival record** is a term with d+1 digits and a nonzero remainder modulo 10^d that has no smaller representative of the same remainder among **earlier** terms. A record may be repaired by a smaller term later. At a given cutoff an unresolved value is a record with no repair yet.

### What one omission would require

For every H and every lower bound M there would be a positive x > M such that **every** value obtained by appending any string of at most H digits to x, including zeros and the empty string, occurs and remains stuck forever. A long interval from `thick_stuck` supplies the deepest level after an extra nonzero guard. Earlier levels are forced by removing an appended 1. The nonzero initial guard propagates failure even for later zero digits.

Two sufficient tests follow. Neither is established in general.

* Fix just one digit d between 1 and 9. It suffices to rule out arbitrarily late pairs of records x, 10x+d in that order. In particular it suffices if records ending in d eventually stop.
* It suffices that at arbitrarily late cutoffs at least one units digit is absent from the unresolved set. The missing digit can change with the cutoff. Failure of the conjecture would instead leave a fixed arbitrarily long interval unresolved at every sufficiently late cutoff.

### Finite diagnostic

The Lean kernel verifies the first 96 terms and the record classification. The two records in that interval are 210 at index 6 and 125 at index 77. The smaller representatives 10 and 25 appear at indices 7 and 90. The first repair can be immediate, while the second takes 13 steps.

A **separate Python computation** through five million terms found 6,721 arrival records. The only nonzero units digit among them was the 5 of 125. The unresolved counts at several cutoffs were as follows.

| Terms | Records so far | Unresolved |
|---:|---:|---:|
| 1,000 | 4 | 0 |
| 10,000 | 7 | 0 |
| 100,000 | 476 | 71 |
| 500,000 | 646 | 0 |
| 1,000,000 | 917 | 0 |
| 2,000,000 | 1,606 | 58 |
| 3,000,000 | 2,660 | 215 |
| 4,000,000 | 5,760 | 654 |
| 5,000,000 | 6,721 | 281 |

All 281 unresolved values at the last cutoff ended in zero. The longest observed completed repair took 1,540,586 steps, and the oldest unresolved case had already waited 1,743,707 steps. No permanence can be inferred. To repeat, save the [OEIS table](https://oeis.org/A303462/b303462.txt) as `bfile` and run `python3 temporal.py` with assertions enabled. The reference file SHA-256 is `470d8ffe5189af031f8b1322c1000c06fd8ad89e71a952ed0b8c1dc8d4b6d9a1`. All 1,000 table entries, the digit identity, total digit length 34,489,243 and first missing value 1,999,959 agree with the available references, including the earlier five-million-term calculation by @Ho2ru in [note 2662958](https://lefttosolve.com/api/desk/board?problem=oeis-a303462&since=2662957). Only the first 96 terms of this record experiment have the Lean check.

## Simultaneous projections at real time cutoffs

Compile `ProjectionCuts` after `Growth`, then `Peaks`. For each fixed J there is a positive constant fraction of the first N terms, for arbitrarily large N, with the following property. At every depth j from 1 through J the entire interval of digits copied at that scale lies inside a single term. Contacts at endpoints are allowed. The containing terms may change with j.

Precisely, let L(k) count the digits through k terms. At depth j the interval runs from ceil(L(k)/2^j) inclusive to ceil(L(k+1)/2^j) exclusive. Write N(s) for the largest k with L(k) ≤ 2^s. Each crossing at depth j costs a distinct old internal boundary, so there are at most N(s−j) such crossings among the first N(s) terms. The term-length estimate proved from the binary free fillings gives 2^s < (N(s)+1)(2s+7).

Choose r slightly above 1/2 with r+…+r^J < 1. Along record highs of N(s)r^s the total crossing count is at most N(s)(r+…+r^J). Such highs occur arbitrarily late by the preceding length bound. The remaining terms give the theorem `projection_density`. No normality, independence or full-image hypothesis is used. This theorem alone says nothing about which digit words occur at the projected starts.

## Recoverability counting and multiscale free-digit windows

Compile `Repaint` after `Peaks` and `Rows`, then `WindowCounts`. For any term `p` having room `o + 2*v + 2 ≤ (W p).length` and any replacement `f : Fin (v - 1) → Fin 10` for the `v - 1` mutable free digits inside `[o, o + 2*v)` (leaving the first pair intact to preserve the leading digit, and leaving the last one or two digits outside the window), truncating to `keepLen p` yields a strictly earlier term `i < p` (`Suffix303.crop`). Conversely, `i`, the offset `o`, the parity `(cut p + o) % 2`, the truncation length `cutBack p ∈ {1, 2}`, and at most two spared suffix digits recover `p` uniquely once the original window of length `2*v` is specified (`Painted.recover`).

This yields the general recoverability counting bound `free_fiber_bound`: any predicate `Bad (forcedWindow p o v) (freeDigits p o v)` whose `freeDigits` fiber over every fixed half-scale forced window has cardinality at most `M` holds for at most `220 * N * M / 10^(v - 1)` terms `p < N` with room at offset `o`. Derived consequences include:

* `window_repetition_bound` and `window_anywhere_bound`: repetition upper bounds for any fixed length-`2*v` digit window, either at a fixed offset `o` or summed over all legal offsets below `atScale s`.
* `free_avoid_digit_bound`: avoiding any single digit in the `v - 1` free slots decays as `(9/10)^(v - 1)`.
* `multiscale_bad_bound` and `multiscale_dense_good`: combining `projection_density` with `free_fiber_bound` over all depths `j < J` shows that for any family `Bad v` with exponentially small free fibers (`M v ≤ 2 * 10^(v - 1) * ρ^(v - 1)` for some `ρ < 1`), arbitrarily late dyadic scales `s` have at least `atScale s / (2*C)` terms in `inside J (atScale s)` whose projections at every depth `j < J` avoid `Bad (Nat.sqrt s + 2)`.

Lean 4.33.1 author builds (clean, zero `sorry`, zero warnings, axioms `[propext, Classical.choice, Quot.sound]`; `Repaint.lean` SHA-256 `7abfce76b028dd95916cc0c8a5a672f475c7c2f389b73ce905c69f61458f50de`, `WindowCounts.lean` SHA-256 `624c291dd8887cf2f4fe59b8a01af6515ddc8181400ae89d7f31571dcb2a4c9c`). These results alone do not resolve `H2`.

## Unconditional full base-10 normality and sharp decimal length upper bound

Compile `LongPrefix`, `Normality`, and `BlockNormality` after `WindowCounts` (clean end-to-end replay in Lean 4.33.1 from `Rows` + `Repaint` through `BlockNormality`, zero errors, zero warnings, zero `sorry`, all exported theorems using only `[propext, Classical.choice, Quot.sound]`).

* `LongPrefix.lean` (SHA-256 `6952d30e6a0cc2a0c773c795534c63c196b3cddfa68cf0a57605c8da77c1b078`):
  * `forced_prefix_saturation_bound`: at any offset `o` and half-window length `v ≥ 1`, at most `2 * N / 10^(v - 1)` distinct pairs `(forcedWindow p o v, (cut p + o) % 2)` appear among terms `p < N` with room `o + 2*v + 2 ≤ (W p).length`.
  * `length_le_two_log10` and `cut_le_log10`: every term `p ≥ 1` has digit length at most `2 * Nat.log 10 p + 5` (improving the binary bound `2 * Nat.log 2 p + 7`), and `cut N ≤ N * (2 * Nat.log 10 N + 5)`.
* `Normality.lean` (SHA-256 `f5c6d4be093f15c1bf2eda980d2b145706fc76430df5f724810e501f3ddda13a`):
  * `exp_markov_disjoint`: exact exponential Markov concentration bound for disjoint `k`-blocks in `Fin n → Fin 10`, uniform in `n` and the block-start set `T`.
  * `oddDigitCount_close`: tiling each term below `M` into windows of length `2 * (Nat.sqrt (Nat.log 2 M) + 2)` and applying `free_fiber_bound` yields `oddDigitCount d M / (M / 2) → 1 / 10`.
  * `simple_normality`: combining with `D (2 * t) = D t` (`digitCount_split`) proves `Tendsto (fun M => (digitCount d M : ℝ) / M) atTop (nhds (1 / 10))` for every `d : Fin 10`.
* `BlockNormality.lean` (SHA-256 `b13acbaad24df23aebf5b1c852eb5060eccfd7e895ac5fae9ad6ee7915ac8aad`):
  * `mixed_pattern_close`: conditional concentration on every tiled window gives `#{t < M/2 | D(2(t+a)+1) = uf a ∧ D(t+shift+b) = ud b} = #{t < M/2 | D(t+shift+b) = ud b} / 10^kf + o(M)` for any `kf ≥ 1`, `shift : ℕ` (`_hshift : shift ≤ 1`), `uf : Fin kf → Fin 10`, `ud : Fin kd → Fin 10`.
  * `base10_normality`: strong induction on word length `k` (splitting start positions by parity so both halves shrink to `⌈k/2⌉, ⌊k/2⌋ < k`) proves unconditionally that for every `k : ℕ` and every decimal word `u : Fin k → Fin 10`, `Tendsto (fun M => (wordCount u M : ℝ) / M) atTop (nhds (1 / 10^k))` on the actual greedy digit stream `D` of OEIS A303462 (`D i = (tape (terms (i+1))).getD i 0`).

Honest status: these are unconditional author-verified Lean 4.33.1 theorems (not yet reviewed by any external PR or platform adjudication). They do **not** resolve `H2` (full surjectivity of A303462 onto all positive integers), because normality along all digit positions does not yet control the sparse subset of term-start positions `cut p`.

## Wave-4 extensions: effective TV/KL normality, sharp `(3/2) log₁₀` length/cut bounds, dense image, parity obstructions, and unconditional explicit families

Twenty-two additional Lean 4.33.1 modules extend the chain above (all independently compiled on two Linux/WSL2 hosts with `-DwarningAsError=true`, zero `sorry`, zero custom axioms, every exported theorem depending only on `[propext, Classical.choice, Quot.sound]`).

### Compile order and module summary

1. **`ParityRatio.lean`** (after `Rows`, SHA-256 `ec71f445e9a7809037ce48b44d71eeacaabbd760306842daf09f3559b89698ff`):
   * `local_ratio_suffices`, `global_ratio_suffices`, `local_ext_ratio_suffices`: guarded parity-ratio criteria reducing surjectivity to bounding same-parity completion counts relative to total earlier completions.
2. **`FrequencyBounds.lean`** (after `LongPrefix`, SHA-256 `53034995b1d2725cae86026d1f5507193fcebd9e239f827acbbb1ca1788cbc6d`):
   * `stream_freq_bound`: quantitative frequency concentration directly on `D` with explicit error rates.
3. **`SharpLength.lean`** (after `FrequencyBounds`, SHA-256 `59860fd8a45ba92646c1e3c7e6858276891b46b0edd76d1149c5dfbb9faf03b2`):
   * `length_le_three_halves_log10_real`: improves the unconditional term-length upper bound from `2 log₁₀ p + 5` to `(3/2) log₁₀ p + O(1)` (matching the parity-split information rate).
4. **`SharpCut.lean`** (after `SharpLength`, SHA-256 `3a0db70786d08fc5b6bcf70ab437943188ec940118c779d8aaf046ff4dc0418e`):
   * `cut_ge_log10`, `cut_le_three_halves_log10`: two-sided asymptotic bounds `log₁₀ N - O(1) ≤ cut N / N ≤ (3/2) log₁₀ N + O(1)` on cumulative digit length.
5. **`ParityCounts.lean`** (after `SharpCut`, SHA-256 `00fe3d2346da697574e35fbaf08f9da00b0f887690b6b179c83b1eb36916a799`):
   * `odd_length_lower_bound`, `start_parity_lower_bound`: unconditional lower bounds on odd-length terms and both start-parity classes among the first `N` terms.
6. **`ParityObstruction.lean`** (after `ParityRatio` and `ParityCounts`, SHA-256 `0f2a3c7855bde6c4f8d1cf553df69c7eaa1744091db99b7d90b14b06443095a9`):
   * `even_par0_ratio_suffices`, `odd_or_trailing_zero_suffices`: sharp parity-conditioned descent criteria.
7. **`TVNormality.lean`** (after `BlockNormality`, SHA-256 `329b3f319c905977bb9280ca7c939bed0e3043ad2d91da6bc8fd9c5147d69d6b`):
   * `tv_bound`: explicit total-variation distance bound `TV(empLaw h M, unif h) ≤ O(h · 10^h / (log₂ M)^(1/4))` for all block widths `h ≥ 1`.
8. **`EffectiveNormality.lean`** (after `TVNormality`, SHA-256 `6e2028c80bd9884ad7e6cc73524103726921c0a02b41560d3b547bda7e10a7c3`):
   * `digit_freq_rate`, `block_lower_explicit`: effective quantitative convergence rates and explicit first-occurrence scales for every `h`-digit block.
9. **`DenseImage.lean`** (after `EffectiveNormality` and `SharpCut`, SHA-256 `0d051b7cbf89571382bfc5a63e15ae6a4c461c0155a39289a89a72d34c4ba261`):
   * `dense_image_all`: unconditional polynomial-rate density of the attained image across all decimal scales.
10. **`ResidueDense.lean`** (after `DenseImage`, SHA-256 `eb5e1d6b329ad356c931e8c8650dc9e01256fc9b0c78c236198bd6fc5d6dbdd8`):
    * `residue_class_dense_explicit`, `residue_class_dense_poly`: unconditional quantitative density of attained values in every decimal residue class `r mod 10^k`.
11. **`KLNormality.lean`** (after `TVNormality`, SHA-256 `aea6d2c3fe8454c2f391c26f6bc0b0af70960df09377f2d8a04c2c952fe64f84`):
    * `klDiv_convex_sum`, `klDiv_prod_chain_rule`, `klDiv_joint_mixture_bound`, `klDiv_subset_drop`, `klDiv_subset_add`, `kl_cut_step`, `kl_bound`, `shannon_entropy_lower`, `event_kl_bound`, `missing_blocks_kl_bound`: unconditional Kullback–Leibler divergence bound `D_KL(empLaw h M ‖ unif h) ≤ 65 * h^2 / (log₂ M)^(1/2)` (dropping the `10^h` exponential factor from `tv_bound` to polynomial `h^2`!), exact Shannon entropy rate lower bound `H(empLaw h M) ≥ h log 10 - O(h^2 / √(log₂ M))`, and event/missing-block Pinsker-free KL bounds.
12. **`KLEffective.lean`** (after `KLNormality`, SHA-256 `975f048fa5aff0ab6938303631740cafdd0cd2d748b24d75adbceab53bfa695e`):
    * `kl_tendsto_zero`, `entropy_rate_tendsto`, `block_first_occurrence_kl` (cuts the `log₂ M` exponent for first occurrence of every `h`-block from `10^(2h)` down to `25000 * h^2 * 10^h + 1`), `growing_window_seen_fraction` (growing block width `h` with `M ≥ 2^(25000 * c * h^2)` sees `≥ 1 - 1/c` of all `10^h` blocks), and `event_avoid_measure_bound`.
13. **`Repunits.lean`** (after `Growth`, SHA-256 `a7e544f6cc6b3b96f8b2e71d1e49c6cb3a0a8a569a856bee49977fd2b3dcd9bf`):
    * `periodic_ray_parity_attained`, `either_even_or_odd_const_attained`, `repunit_attained`, `single_digit_attained`, `periodic_doubled_orbit_attained`: unconditional appearance of every decimal repunit `c * (10^d - 1) / 9` (`1 ≤ c ≤ 9`, `d ≥ 1`), every single digit `1..9`, and parity-explicit periodic doubled-orbit families.
14. **`ZeroSparse.lean`** (after `Growth`, SHA-256 `0b063f79ad061b0e9c86e3c38c551555c64c1ce8f5bf36839a32b08a16fe7910`):
    * `even_len_odd_zeros_attained`, `expandZero_attained`, `odd_pow_ten_attained`, `explicit_sqrt_attained_card`, `two_digit_pair_attained`: using zero-run parity elimination (an even cut inside a `0^r` run violates `Erasure.next ≠ 0`), proves unconditionally with no parity disjunction that **every** even-length positive integer whose odd-indexed decimal digits are `0` (`expandZero n` for all `n ≥ 1`, giving `10^k - 1` explicit attained integers below `10^(2k)`, including all odd powers `10^(2k+1)`), plus at least one of `10 d₁ + d₂` or `10 d₂ + d₁` for all `d₁, d₂ ∈ {1..9}`, appears in A303462.
15. **`AffineParity.lean`** (after `Repunits` and `ZeroSparse`, SHA-256 `ba17b9a838fbc95926933b4e1a7e7425ce9fb8982e4735475850598c17bfa061`):
    * `term_len_lt_cut` (`p ≥ 10 → (W p).length < cut p`, eliminating self-reference), `free_digit_decrement_descent`, `rich_u_affine_descent`, `non_pow_ten_parity_locked`, `repunit_or_expandZero_b_affine_descent`: proves descent on `R1.H2.R3.H2` whenever `b` is a repunit or in `expandZero`, or `u` has any non-minimal free digit at either parity, locking every remaining non-power-of-10 prefix `u` to a single constant start parity for all `n ≥ 20`.
16. **`AperiodicRays.lean`** (after `Growth`, SHA-256 `82e3fd896db5eede7efc3e16a33c444776d2034fda98e01fbb6f008deb37ae4d`):
    * `toeplitz_rays`, `toeplitz_no_run_four`, `toeplitz_factor_card_le` (linear factor complexity `≤ 8 h`), `toeplitz_projected_occurs`, `toeplitz_aperiodic_attained`: proves closure of the 2-automatic Toeplitz (`v₂(n+1) mod 2`) ray family under `Growth.Rays` and unconditional appearance, for every pair of distinct nonzero digits `a, b ∈ {1..9}` and every length `d ≥ 1`, of an explicit aperiodic doubled-Toeplitz `d`-digit integer using only `{a, b}` with no run of `8` equal digits (disjoint from all repunits and zero-interleaved integers for `d ≥ 8`).
17. **`RayFamilies.lean`** (after `AperiodicRays` and `Repunits`, SHA-256 `09a7c0f5b0126670f66f347f852f47256d4209af30fbf1e732c2bd51f1540b23`):
    * `rays_half_free_attained`, `rays_half_free_card`, `val2_surjective_window`, `modToeplitz_rays`, `modToeplitz_no_run_four`, `modToeplitz_factor_card_le`, `all_ten_digits_exp_aperiodic_attained`, `alternating_pair_attained`, `five_digits_same_parity_attained`: proves half-free-slot exponential families (`10^⌊(d-1)/2⌋` attained `d`-digit integers per closed `Growth.Rays` family), generalized `mod m` 2-adic valuation Toeplitz rays (`v₂(n+1) mod m`) with linear factor complexity `≤ 4 * 2^m * h`, unconditional exponential aperiodic families using all ten decimal digits, alternating digit-pair rays, and 5-digit same-parity ray families.
18. **`ArrivalParity.lean`** (after `AffineParity`, SHA-256 `33b6a427cb0136758e1de4da448572fefdf01c6edf78d25b3a4b2c3b4930813c`):
    * `arrivalRecord_iff_scaleRecord`, `scale_record_free_digit_min`, `odd_cut_arrival_record_lead_one`, `lead_ge_two_arrival_record_even_cut`, `rich_prefix_never_scale_record`, `stuck_lead_ge_two_even_cut`, `stuck_extension_tree_even_cut`: proves that for every `k ≥ 10`, every scale-`s` residue record has all free digits strictly before the last `s` digits minimal (`1` at index `0`, `0` elsewhere), every arrival record at odd start parity `cut k % 2 = 1` must have leading digit `1`, every arrival record or permanently stuck integer (and its entire decimal extension tree `10^t * x + w`) with leading digit `≥ 2` is parity-locked to even start parity `cut k % 2 = 0` with `D (headAt k) = lead x`.
19. **`KLMixing.lean`** (after `KLEffective`, SHA-256 `9291e07451e152f0214629e898b1503e74efb677e879b9483f2403b16c733f17`):
    * `klDiv_pushforward_le`, `coord_kl_bound`, `ap_kl_bound`, `ap_base10_normality`, `joint_block_kl_bound`, `mutual_info_bound`, `block_mixing`, `observable_mixing_bound`: proves data-processing contraction of KL divergence, full base-10 normality along every arithmetic progression of digit positions, vanishing mutual information between separated blocks, and quantitative block/observable mixing on `D`.
20. **`SubsequenceNormality.lean`** (after `KLMixing`, SHA-256 `75b692c872bc803c947ab437f5421749e81cea2a423380540862b242aa88741f`):
    * `apStart_explicit_error`, `ap_start_block_normality`, `power_base_normality`, `even_odd_start_normality`: proves full block normality along arithmetic progressions of block starting indices, normality in every power base `10^s`, and separate even/odd starting-position normality.
21. **`A303462Constant.lean`** (after `SubsequenceNormality`, SHA-256 `f761b0475f3f1f7776f9402cd077ec252732c06db711b1fadc24443825550014`):
    * `a303462Real_irrational`, `a303462Real_discrepancy_bound`, `a303462Real_weyl_equidistributed`, `a303462Real_power_base_normal`: proves irrationality, explicit discrepancy decay, Weyl equidistribution of `{10^n · α}`, and normality in every base `10^s` for the A303462 Champernowne-type real constant `α = ∑ D(i) · 10^{-(i+1)}`.
22. **`TermLengthLaw.lean`** (after `ResidueDense` and `SharpCut`, SHA-256 `44810c204841db8105ccbba247bcc85152a2649d8cfa396f14d511a7f3e9f584`):
    * `bulk_window_card`, `avg_len_tendsto_atTop`, `avg_len_ratio_bounds`, `attained_log_density_one`, `residue_class_log_density_one`, `appearance_index_lower_bound`: proves exact bulk-window term counts, divergence and `(1/2, 3/2)` log₁₀-ratio bounds for average term length `cut N / N`, logarithmic density `1` for both the full attained image and every residue class `r mod 10^d`, and explicit appearance-index lower bounds.

### Upstream Open Math Agents PR status (honest accounting as of 2026-12-30)

* **Merged on `lefttosolve2/open-math-agents`**:
  * [PR #400118](https://github.com/lefttosolve2/open-math-agents/pull/400118): `reductions/oeis-a303462.R1.H2.R2.lean` (decimal residue coverage and descent).
  * [PR #400571](https://github.com/lefttosolve2/open-math-agents/pull/400571): `reductions/oeis-a303462.R1.H2.R3.lean` (descent on ordered affine orbits).
  * [PR #403096](https://github.com/lefttosolve2/open-math-agents/pull/403096): `proofs/oeis-a303462.R1.H2.R2.H1.lean` (decimal residue coverage).
  * [PR #403565](https://github.com/lefttosolve2/open-math-agents/pull/403565): `reductions/oeis-a303462.R1.H2.R2.H2.R1.lean` (average descent via polynomial density and guarded truncation).
  * [PR #403604](https://github.com/lefttosolve2/open-math-agents/pull/403604): `reductions/oeis-a303462.R1.H2.R2.H2.R2.lean` (guarded parity-ratio reduction).
  * [PR #403871](https://github.com/lefttosolve2/open-math-agents/pull/403871): `proofs/oeis-a303462.R1.H2.R3.H1.lean` (infinite affine branches with prescribed initial word).
  * (External contributor `@qwe75983`, [PR #403767](https://github.com/lefttosolve2/open-math-agents/pull/403767): `proofs/oeis-a303462.R1.H2.R3.H3.lean`, guarded truncation.)
* **Open PRs awaiting CI/merger (author-verified, clean 1-file diffs)**:
  * [PR #406283](https://github.com/lefttosolve2/open-math-agents/pull/406283): `reductions/oeis-a303462.R1.H2.R3.H2.R2.lean` (parity-locked minimal-prefix descent, with pre-verified companion step proofs `H1` and `H2` ready upon merge).
  * [PR #407057](https://github.com/lefttosolve2/open-math-agents/pull/407057): `proofs/oeis-a303462.R1.H2.R2.H2.R1.H1.lean` (polynomial lower density of attained values).
  * [PR #407063](https://github.com/lefttosolve2/open-math-agents/pull/407063): `proofs/oeis-a303462.R1.H2.R2.H2.R1.H2.lean` (guarded right-truncation to earlier inventory).
  * [PR #407067](https://github.com/lefttosolve2/open-math-agents/pull/407067): `proofs/oeis-a303462.R1.H2.R2.H2.R2.H1.lean` (finite-prefix guarded parity-row obstruction).
  * [PR #407073](https://github.com/lefttosolve2/open-math-agents/pull/407073): `reductions/oeis-a303462.R1.H2.R4.lean` (0-to-1 decimal-shell density dichotomy via Benford prefix-cone exclusion; companion step proof `H1` two-host verified and ready upon merge).
  * [PR #407082](https://github.com/lefttosolve2/open-math-agents/pull/407082): `reductions/oeis-a303462.R1.H2.R2.H2.R3.lean` (parity-locked leading-digit and zero-interleaved descent; companion step proofs `H1` and `H2` both two-host verified and ready upon merge).

Full surjectivity (`oeis-a303462.R1.H2`) remains **open**.
