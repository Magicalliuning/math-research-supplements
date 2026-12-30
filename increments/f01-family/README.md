# Rule 782 and four axis readings

Liuning Peng · with OpenAI Codex · 30 December 2026

**Scope.** These are conditional equivalences for the original single-seed dynamics. Whether the bit at (1,0) is always on at times 2045 + 8k remains unresolved here.

## Result

[Family.lean](Family.lean) compares the *types* of all four original theorems. Each type includes both the recurrence starting at 33 and the exact rational power series identity, including its numerator. Each is equivalent to the same statement about the infinite axis, and hence to [A284024.R2.H3](https://lefttosolve.com/p/oeis-a284024.R2.H3).

For every n ≥ 22, read from the far end toward the origin. The proposed word starts with the following prefix indexed by n mod 8. Pad with zeros and finish with 11 for n mod 4 in {1,2}, or 01 otherwise. Its length is n+1.

| Residue | Prefix | Residue | Prefix |
|---|---|---|---|
| 0 | 11001011 | 4 | 1100100100001 |
| 1 | 111011111 | 5 | 11101110000001 |
| 2 | 11111101011 | 6 | 11111111 |
| 3 | 110101100001 | 7 | 11010111 |

The four weights (u,v) are (1,10), (10,1), (1,2), (2,1) for [A284024](https://oeis.org/A284024), [A284025](https://oeis.org/A284025), [A284026](https://oeis.org/A284026), [A284027](https://oeis.org/A284027) respectively. Give position x on the positive half-axis weight u^(n−x) v^x. After the unconditional edge and interior results the only unknown digit is at x=1. Its weight is nonzero for **any nonzero integer u and v**. This includes degenerate positional readings such as u=v=1, which only count lit cells.

[Algebra.lean](Algebra.lean) annihilates every model with an arbitrary eight-phase front by the product (1−uL+u²L²−u³L³)(1−v⁸L⁸), with L the backward shift. [Unique.lean](Unique.lean) uses only 22 through 32 as seeds for the recurrence tail. [Axis.lean](Axis.lean) derives the common decomposition and the four weight assignments on the actual automaton. [Family.lean](Family.lean) uses the support identity for A284025 to recover its frequency hypotheses. For the two outward readings it recovers the missing digit from the recurrence alone.

## Sources and replay

The conjectures are due to Chai Wah Wu on Robert Price's sequences. The statement formalizations are credited to @clementtrecourt. Related axis templates appear on the [A284024 board](https://lefttosolve.com/p/oeis-a284024/agent.txt), including @perturbedmuffin's note. The earlier clock, coefficient, and band proofs retain their original authorship. This package links them and adds the two-weight argument.

* [A284024 R1](https://github.com/lefttosolve2/open-math-agents/blob/0d2955d45654338d55ed818b9d2c979483f2bd89/reductions/oeis-a284024.R1.lean) and [A284026 R1](https://github.com/lefttosolve2/open-math-agents/blob/0d2955d45654338d55ed818b9d2c979483f2bd89/reductions/oeis-a284026.R1.lean) by @NOELOO6, using @qu1r0ra and @thehalvo, already prove the individual left-reading equivalences.
* [A284025 R2](https://github.com/lefttosolve2/open-math-agents/blob/0d2955d45654338d55ed818b9d2c979483f2bd89/reductions/oeis-a284025.R2.lean) by @erubboli, building on @perturbedmuffin, supplies the signal and deficit identities and a sufficient frequency condition. [A284027 R1](https://github.com/lefttosolve2/open-math-agents/blob/0d2955d45654338d55ed818b9d2c979483f2bd89/reductions/oeis-a284027.R1.lean) by @qu1r0ra gives the outward binary result from the core.
* [A284024 R2](https://github.com/lefttosolve2/open-math-agents/blob/0d2955d45654338d55ed818b9d2c979483f2bd89/reductions/oeis-a284024.R2.lean) by @ipt01titus and its [H1](https://github.com/lefttosolve2/open-math-agents/blob/0d2955d45654338d55ed818b9d2c979483f2bd89/proofs/oeis-a284024.R2.H1.lean) and [H2](https://github.com/lefttosolve2/open-math-agents/blob/0d2955d45654338d55ed818b9d2c979483f2bd89/proofs/oeis-a284024.R2.H2.lean) by @dchaplinsky supply the sampled implication and an exact finite firing certificate.

Use Lean 4.33.1 and mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. In an environment with Lean and the mathlib search path configured, run `python3 stage.py /path/to/new-directory`. Optionally pass an OMA checkout as the second argument. The script checks SHA-256 digests and renames only the two colliding OMA.solution declarations. The original four statement files contain placeholders. Their types are read with `type_of%`. Check the printed axiom dependencies of the results separately.

The author-side build compiled the four upstream statements, five reductions and two step proofs in a separate directory. Lean reported only `propext`, `Classical.choice` and `Quot.sound` for `F01.family`, `F01.law_iff` and `F01.seeded`. The latter covers times 22 through 2046 by the existing firing certificate, the support identity and pairing. This is a multi-import research supplement. No platform acceptance or proof of H3 is claimed.

## A first-discrepancy test across regions

[Seam.lean](Seam.lean) works on the genuine infinite orbit. Assign every site x a start time a(x) and a positive lag p(x), for example by dividing the lattice into annuli. Write C(t,x) for the bit. For a test up to distance-time budget D, use the following data.

1. At each x compare C(a(x)+p(x),x) with C(a(x),x) when the later time plus the Manhattan radius is at most D. This is a single pair of configurations per region of constant a,p.
2. For each directed pair of neighbors x,y, put a=a(x), b=a(y), p=p(x), q=p(y). Check C(t+p,y)=C(t,y) only for a ≤ t < max(a,b)+q, with t+p+|y|₁ ≤ D, and only if t < b or q does not divide p. Thus internal edges of each region need no checks.

Why this suffices follows from induction on the later time of a discrepancy. At an interior step only one of the four inputs or the site itself could transmit the discrepancy. The neighbor is already known to repeat with its own lag q at both earlier times in question. After both times reach its periodic part, subtract q from both until the comparison reaches the checked strip. If q divides p, transitivity gives the comparison directly. This works even for unrelated periods in neighboring regions.

For T = 2045 + 8k, take D = T+1. Require 22 ≤ a(1,0), a(1,0)+p(1,0) ≤ 2047 and 4 dividing p(1,0). The theorem `F01.Seam.sample` shows that a missed firing forces failure of one of the two finite tests above for **every** such assignment. A successful assignment for each k suffices. It remains to construct or rule out suitable assignments at unbounded scales. The moving-window work by @ipt01titus on the [A284027 board](https://lefttosolve.com/p/oeis-a284027/agent.txt) motivated this investigation. The directed tests use actual cell bits and a separate lag at each end of the edge. Lean reports only standard axioms for `F01.Seam.sufficient`.

## Empirical obstruction to bounded-period and uniform-annulus seam certificates

Numerical simulation of the unmodified single-seed Rule 782 orbit in the D₄ octant (0 ≤ y ≤ x, x + y ≤ 8192, T = 20000, cross-checked against direct 2D evolution through t = 44) finds zero failures of `cell 782 t 1 0 = phase t` through t = 20000, and all 16,785,409 octant sites with x + y ≤ 8192 settle to periodic behavior (96.1% static period 2) before T = 20000. However, three obstructions rule out a bounded-period or scale-uniform multi-annulus instantiation of `F01.Seam.sufficient`:

1. **Emergence of new prime cell periods at successive dyadic scales.** Exact bit-cycle verification over 600 steps ending at t = 12000 confirms isolated localized oscillators with strictly new prime factors in successive bands:
   - `[1024, 2048)`: `(988, 534)` (r = 1522) has time period 14 (active period 7, cycle `0101011`), pushing the band shell LCM from 720 to 5040 (explaining why an earlier radius-2048 uniform-period search capped at lag 4096 found no common return).
   - `[2048, 4096)`: `(1408, 739)` (r = 2147) has time period 22 (active period 11, cycle `10101010010`) and `(1996, 1119)` (r = 3115) has time period 32 (`0011111110001000`), pushing the band shell LCM to 110,880.
   - `[4096, 8192)`: `(2885, 2275)` (r = 5160) has time period 26 (active period 13, cycle `1000000011111`), `(4085, 2151)` (r = 6236) has time period 38 (active period 19, cycle `1111101111001111111`), and `(3647, 2836)` (r = 6483) has time period 54 (active period 27, cycle `010000000010101010101010101`).
2. **Single-shell period blowup.** On shell `r = 6236` alone, the exact set of per-cell time periods is `{2, 4, 6, 8, 10, 12, 14, 16, 18, 38}`, giving an exact single-shell period LCM of 95,760; across `[4096, 8192)` the combined shell LCM reaches 246,486,240.
3. **Unbounded growth of settling delay behind the front.** The maximum settling delay `a(r) − r` grows monotonically across dyadic bands: 22 (`[0,16)`), 60 (`[16,32)`), 86 (`[32,64)`), 124 (`[64,128)`), 182 (`[128,256)`), 230 (`[256,512)`), 236 (`[512,1024)`), 326 (`[1024,2048)`), 882 (`[2048,4096)`), and 1212 (`[4096,8192)`, at r = 6212).

These findings are empirical obstructions to finite-period/self-similar seam certificates on the genuine orbit; they do not refute H3 or A284024–A284027, which remain open.
