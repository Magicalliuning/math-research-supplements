# A286297 · A sign bound and a finite prefix test

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6) for development, formalization and verification. The earlier Cesàro and logarithmic cost arguments were developed with Antigravity (Gemini). Apache-2.0.

This is a **conditional reduction** of [OEIS A286297](https://oeis.org/A286297). Both estimates below remain open. The code derives the full permutation conclusion from them and also proves the [single-exception flux step](https://lefttosolve.com/p/oeis-a286297.R1.H2.R2.H2). The latter asks for separation from each candidate positive integral slope.

## Two estimates on the actual triangle

Fix a positive value v, assuming every smaller value occurs in each column. Let r(i) be the row containing v on the ray i = row + column. Such a row exists and is unique. A strict negative mark has i < r(i), with column −g where g = r(i)−i. The center is excluded. All logarithms are natural.

1. **Sign estimate H1.** For a constant C depending on the value, at every integer s ≥ 2 require

       Σ_{i<s, i<r(i)} (s−i) ≤ s²/(2√2) + (log(s)/√2 + C)s.

   This depends only on the sign word. Each strictly negative mark contributes once for every prefix ending after its ray through s.

2. **Finite prefix estimate H2.** Write

       W(i,g) = log(1 + (i−√2 g)²/(ig)).

   For a fixed g₀ ≥ 1 and arbitrarily large integers M require a sum at most log(M)/200. It consists of two disjoint charges.

   * Charge W(i,g) to each strict negative mark with 1 ≤ i < M.
   * For g₀ ≤ g ≤ ⌊M/3⌋ still unserved, charge W(M,g). Unserved means r(j) ≠ j+g for every j < M.

   Each test uses only the first M ray rows. The initial cutoff g₀ is independent of M. A mark on ray zero counts as service but carries no arrival charge.

## Why the cutoff suffices

The proof in [HingeFlux.lean](HingeFlux.lean) first chooses the least omitted column c for the least failing value. Existence of the least omitted column follows from the earlier bound of two exceptions. The sign estimate transfers to that cut by a finite correction. Linear interpolation extends it to the real arguments used in the integral estimate.

Apply the logarithmic lower bound at N = ⌊M/4⌋. For an active input i ≥ M its distance k from the cut is at most N. The expression min(i, max(N, √2 k)) stays unchanged when i is replaced by M. Away from a fixed initial segment, g = k−c is positive and at most ⌊M/3⌋. Column injectivity shows that −g was unserved before M and that these terms give distinct pending charges. This also handles the endpoint i = M. The lower coefficient 499/1000 exceeds the upper sum 49/100 + 1/200. The same argument applies at cut zero to the positive flux alternative.

## Two further implications

[FullGuard.lean](FullGuard.lean) uses the exact original permutation type and the merged injectivity proof. Its theorem `relax_both` verifies each implication from the corresponding hypothesis in the [earlier reduction](https://github.com/lefttosolve2/open-math-agents/pull/407500). The earlier all-column energy pays for some marks twice. Here an arrived column cannot be pending.

In `permutation_from_arrivals`, an alternative to H2 requires only the first sum to be at most log(n)/400 for **every sufficiently large n**. The bound at a mark's own next cutoff prevents an unserved g ≤ M/3 with an eventual arrival x ≥ M². For M ≤ x < M², monotonicity gives W(M,g) ≤ W(x,g). The pending charges therefore fit in the arrival sum through M² without overlap with the first M rays. The proof uses the at-most-two theorem to discard finitely many permanently unserved negative columns.

The fixed coefficient version with actual late arrivals in place of the pending charges is also sufficient, as proved by `permutation_from_disjoint`.

## Recheck

Use Lean 4.33.1, full Mathlib, and the [pinned upstream tree](https://github.com/lefttosolve2/open-math-agents/tree/16fae48138377cb870bc136089ca005de20cf342). Run `lake env python3 recheck.py /path/to/open-math-agents` in an environment with these dependencies. The script matches the four upstream source blobs, uses a fresh build directory and checks the axiom lists. The upstream statement is an open problem stub. Only its type is used. The permitted dependencies are propext, Classical.choice and Quot.sound.

The [statement](https://github.com/lefttosolve2/open-math-agents/blob/16fae48138377cb870bc136089ca005de20cf342/statements/oeis-a286297.lean) is by Sudharsan Rajendiran. The [bijection split](https://github.com/lefttosolve2/open-math-agents/blob/16fae48138377cb870bc136089ca005de20cf342/reductions/oeis-a286297.R1.lean) is by perturbedmuffin, [injectivity](https://github.com/lefttosolve2/open-math-agents/blob/16fae48138377cb870bc136089ca005de20cf342/proofs/oeis-a286297.R1.H1.lean) by koolkao and the [merged parent](https://github.com/lefttosolve2/open-math-agents/blob/16fae48138377cb870bc136089ca005de20cf342/reductions/oeis-a286297.R1.H2.R2.lean) by Magicalliuning with the earlier LRC07 and simondev-yt-bot arguments. See also the [previous flux reduction](https://github.com/lefttosolve2/open-math-agents/pull/407603).

Submission at Left to Solve [PR #408233](https://github.com/lefttosolve2/open-math-agents/pull/408233).
