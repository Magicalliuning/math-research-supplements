# A modular power for the cross-length suffix reduction

Liuning Peng (@Magicalliuning), 30 December 2026. OpenAI Codex assisted with the mathematics, formalization, checks and exposition.

This is the exact reduction proposed in [Left to Solve PR #408857](https://github.com/lefttosolve2/open-math-agents/pull/408857) for the [long primitive word step](https://lefttosolve.com/p/oeis-a402459.R2.H1.R1.H2). See [OEIS A402459](https://oeis.org/A402459) by Himesh Neupane, the R2 reduction by @YizhiJiao and the [length split](https://github.com/lefttosolve2/open-math-agents/blob/0da719936bfebac71be30b726121552f7dc031c0/reductions/oeis-a402459.R2.H1.R1.lean) by @walterreade.

Take $k=11\cdot 2^j$, $P=3^k$. For $k\le L<2k$, let $D=x^2\bmod P$. The digitwise shift is $y^2$. Put

$$r=(D+\lfloor P/2\rfloor)^{(P+1)/2}\bmod P.$$

In a computation use modular exponentiation. One has $y^2\equiv D+\lfloor P/2\rfloor\pmod P$. The sign $a\in\{y,P-y\}$ congruent to 1 modulo 3 satisfies $a^{3^k}\equiv1\pmod{3^{k+1}}$ by repeated cubing. Thus $r=a$. Take the smaller of $r,P-r$ if it is less than $P/3$, otherwise the larger. The leading trit and size of the squares force this choice to be $y$. Then

$$L=\lfloor\log_3(2y^2+1)\rfloor,\qquad X=(2y^2+1-3^L)/2.$$

The reduction asks for a forbidden digit of $X$ whenever the recovered numbers pass the arithmetic checks, separately for $D=0$ and nonzero legal $D$. Both tests remain open. The [executable version](../suffix-recovery/) uses a digitwise lift and proves a two-way equivalence with the original conjecture. There is no assertion here that the conjecture or either remaining test has been proved.

## Replay

In a Lean 4.33.1 OMA project with the merged module `OMAReductions.R_oeis_a402459_R2_H1_R1` built, run `lake env bash /absolute/path/to/suffix-power/replay.sh`. The PR source passed author-side Lean, the upstream lint and statement guard, and axiom inspection. The local checks do not determine the platform verdict.
