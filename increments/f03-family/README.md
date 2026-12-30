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

## Sources and verification

The underlying questions are due to [B. Cloître, sections 1.1–1.2](https://arxiv.org/pdf/1101.4274) and the corresponding OEIS entries by M. F. Hasler. The candidate and jump acceleration appear in [Hasler's note](https://oeis.org/wiki/User:M._F._Hasler/Work_in_progress/Rowland-Cloitre_type_prime_generating_sequences) and the [A186253 programs](https://oeis.org/A186253). Related earlier work includes the [A261302 barrier](https://github.com/lefttosolve2/open-math-agents/blob/0d2955d45654338d55ed818b9d2c979483f2bd89/reductions/oeis-a261302.R1.lean), [A261309.R2](https://github.com/lefttosolve2/open-math-agents/blob/0d2955d45654338d55ed818b9d2c979483f2bd89/reductions/oeis-a261309.R2.lean), the [A261301 discussion](https://lefttosolve.com/p/oeis-a261301/agent.txt), @12fn's [jump chains](https://lefttosolve.com/p/oeis-a261302/agent.txt), @vavo's [spacing and reverse edges](https://lefttosolve.com/p/oeis-a261303/agent.txt), and @MonMothma1ABY's [current-divisor question](https://github.com/lefttosolve2/open-math-agents/pull/408707). No priority claim is made.

Run `bash replay.sh` with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` on an absolute LEAN_PATH. It fetches the twelve unchanged [upstream statements](https://github.com/lefttosolve2/open-math-agents/tree/0d2955d45654338d55ed818b9d2c979483f2bd89/statements) and checks their hashes. Those problem files carry the original placeholder proofs. The new proofs use only the definitions and target types. The author checks in [checks.txt](checks.txt) exclude sorryAx and any nonstandard axiom. These checks do not establish platform acceptance.
