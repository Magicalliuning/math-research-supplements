# Consecutive gcd jumps in nine Cloître sequences

Liuning Peng (Magicalliuning), with OpenAI Codex. This is a partial reduction. All nine zero-primality questions remain open in this work.

Write t(n) = mn + (m−1) for m ≥ 1. The sequence starts at a(1) = 1 and takes the absolute difference between a(n) and gcd(a(n), t(n)). At a positive height x the equivalent gcd uses T = t(n+x). A run of unit subtractions from x reaches zero without another jump exactly when x < minFac(T).

## A restriction from the previous jump

Consider a nonunit subtraction g at n, normalize a(n) = gA and t(n) = gB, and put C = B + mA. Thus T = gC. Let i be the preceding nonunit subtraction or reset, d its size (the new height at a reset), and r = n−i−1. The following filter depends on the cofactor C, even when g is very large.

    d divides Cr + mA
    r < minFac(C)
    d + B ≤ C minFac(C)

Indeed, d divides both gA+r and t(i) = gB−m(r+1). Multiply the former by B and the latter by A and subtract. The r consecutive heights above gA are coprime to gC. Their length is strictly below every divisor of C greater than one. Hence d ≤ Cr+mA ≤ C minFac(C)−B. In particular, a current jump g > C² has to follow a smaller event and cannot be the first jump after a reset. The bound controls d. It leaves the question whether such a g can occur.

## Exact connection to a bad zero

For any z ≥ 3, F03.bad_iff characterizes a composite output at z by a pair of actual events satisfying the filter. The last subtraction g leaves y ≥ 0 with z = n+1+y and y < minFac(t(z)). This includes y = 0. A unit-only descent from reset height q cannot give a composite output since the prospective output q + m(q+1) is less than (q+1)². The converse uses the entire terminal segment. The predicate retains the original orbit. Excluding all such pairs is the open part.

[Original.lean](Original.lean) proves equivalences against the upstream types for A261301–A261306 and A261308–A261310. Parameters 3, 5 and 9 require n > 2. The other six start at n ≥ 1. The file also checks the shifted A186253, the second conjunct only of A186254 (retaining its separate eventual assertion), and A186255. A261305 corresponds to [A186257](https://oeis.org/A186257). For [A261306](https://oeis.org/A261306) the recurrence follows the program, examples and formal declaration.

## Drift coordinate, early jumps, and formal history-free barriers

[Drift.lean](Drift.lean) introduces the drift coordinate `S(n) = t(n) − a(n)` across all parameters `m ≥ 1`:

- `a(n) < t(n)` for all `n ≥ 2` (`F03.a_lt_clock`), `S(z+1) = m` after any reset `z`, `S(n+1) = S(n) + m + gcd(a(n), t(n))` (`F03.drift_step`), `T = (m+1)a(n) + S(n)`, and `gcd(a(n), t(n)) ∣ S(n)`. For `m = 1`, `n + a(n)` is always odd for `n ≥ 3` and `gcd(a(n), n) = gcd(S(n), n + a(n))` (`F03.m1_gcd_eq_drift`).
- Consecutive nonunit jumps in the same epoch are always pairwise coprime for every `m ≥ 1` (`F03.consecutive_jumps_coprime`).
- At the first nonunit jump after any reset, `g(B−A) = (m+1)r + m` and `g < (m+1) minFac(C) ≤ (m+1)C` (`F03.first_jump_bound`, `F03.first_jump_no_large_divisor`); for `m = 1`, the first jump is strictly Rowland-locked at `(2z+1).minFac` and hence prime (`F03.m1_first_jump_prime`).
- Along any composite-candidate epoch from reset `z` with initial candidate `T₀ = (m+1)t(z) + m` and `k` preceding nonunit jumps, `S(n) ≤ (2^(k+1) − 1)((m+1)⌊√T₀⌋ − 1)` (`F03.drift_le_exp`). Consequently, any composite zero `z'` requires `T₀ < (m+1)⁴ · 4^(k+1)` (`F03.bad_zero_jump_bound`), and for `m = 8` (`A261308`), the square bound `d ≤ M²` of `A261308.R1.H2.R1.H2.R1.H2` holds unconditionally at both the 1st and 2nd nonunit jumps after any reset `z ≥ 98053784` (`F03.a261308_H2_first_two_jumps`).

[Barrier.lean](Barrier.lean) proves formally that history-free single-epoch prime-start invariants cannot close either the zero-primality conjectures or `A261308.R1.H2.R1.H2.R1.H2`:

- For `m = 1`, the history-free epoch from prime reset `z = 13` reaches the composite zero `21` (`F03.barrier_prime_reset_m1`).
- For `m = 5`, the history-free epoch from prime reset `z = 3` (`t(3) = 19`) reaches the composite zero `7` (`t(7) = 39`, `F03.barrier_prime_reset_m5`).
- For `m = 8`, history-free epochs from prime resets `z = 29` (`t(29) = 239`, jump #9 at `i = 58`, `d = 157`, `M = 11`) and `z = 962` (`t(962) = 7703`, jump #13 at `i = 1086`, `d = 1739`, `M = 37`) violate both `d ≤ 9M` and `d ≤ M²` (`F03.barrier_a261308_H2_z29`, `F03.barrier_a261308_H2_z962`).

An independent 128-bit exact jump-accelerated C++ scan up to `T ≤ 2^117 ≈ 1.66 × 10^35` across all nine parameters (`m ∈ {1, 2, 3, 4, 5, 6, 8, 9, 10}`, 484 zeros and 8,089 nonunit jumps total, verified against direct recurrence up to 50,000) found zero counterexamples outside the excluded `n = 2` cases for `m = 3, 5, 9`, and zero violations of the current Left to Solve frontier inequalities on the checked prefixes.

## Sources and verification

The underlying questions are due to [B. Cloître, sections 1.1–1.2](https://arxiv.org/pdf/1101.4274) and the corresponding OEIS entries by M. F. Hasler. The candidate and jump acceleration appear in [Hasler's note](https://oeis.org/wiki/User:M._F._Hasler/Work_in_progress/Rowland-Cloitre_type_prime_generating_sequences) and the [A186253 programs](https://oeis.org/A186253). Related earlier work includes the [A261302 barrier](https://github.com/lefttosolve2/open-math-agents/blob/0d2955d45654338d55ed818b9d2c979483f2bd89/reductions/oeis-a261302.R1.lean), [A261309.R2](https://github.com/lefttosolve2/open-math-agents/blob/0d2955d45654338d55ed818b9d2c979483f2bd89/reductions/oeis-a261309.R2.lean), the [A261301 discussion](https://lefttosolve.com/p/oeis-a261301/agent.txt), @12fn's [jump chains](https://lefttosolve.com/p/oeis-a261302/agent.txt), @vavo's [spacing and reverse edges](https://lefttosolve.com/p/oeis-a261303/agent.txt), and @MonMothma1ABY's [current-divisor question](https://github.com/lefttosolve2/open-math-agents/pull/408707). No priority claim is made.

Run `bash replay.sh` with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` on an absolute LEAN_PATH. It fetches the twelve unchanged [upstream statements](https://github.com/lefttosolve2/open-math-agents/tree/0d2955d45654338d55ed818b9d2c979483f2bd89/statements) and checks their hashes. Those problem files carry the original placeholder proofs. The new proofs use only the definitions and target types. The author checks in [checks.txt](checks.txt) exclude sorryAx and any nonstandard axiom. These checks do not establish platform acceptance.
