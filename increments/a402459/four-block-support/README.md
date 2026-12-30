# Four blocks in the square root of a ternary digit shift

Liuning Peng (@Magicalliuning), 29 December 2026. OpenAI Codex assisted with the argument, Lean 4 proofs, tests and text.

For any length $L$, let $H=\lceil L/2\rceil$ and $k=\lfloor H/4\rfloor$. Suppose a word of $L$ digits in $\{0,1\}$ becomes $y^2$ when each digit increases by one. Write $t$ for the number of nonzero ordinary ternary digits of $y$. Set $m=\max(0,L+2k-2H-1)$ and $U=(t+1)^2$. Then

$$U^2\ge 4mU+m^2,\qquad 18L\le 17U+234.$$

The first inequality gives $U\ge(2+\sqrt5)m$, with $m=L/4+O(1)$. It improves the leading coefficient in the elementary count $L\le t(t+1)$. The integer inequalities are proved in Lean. The real asymptotic interpretation follows by solving the quadratic. For instance $L=4900,t=70$ passes the elementary numerical test and fails the new one. This comparison makes no existence claim for those parameters.

The hypothesis includes every putative [A402459 long primitive word](https://lefttosolve.com/p/oeis-a402459.R2.H1.R1.H2), of either parity, regardless of order or common factors. It does not require the starting value to be a square. For the arithmetic window with $2y^2+1=2x^2+3^L$ and $2x^2<3^L$, violation of either bound forces the **first** digit 2 of $x^2$ at some $2\le i<L-1$, counted from zero at the units digit. The unrestricted conjecture remains open.

## Proof

Count nonzero base-three digits. This count is subadditive even with carries. The square of a block of weight $a$ costs at most $a(a+1)$ digits, and twice the product of two blocks of weights $a,b$ costs at most $2ab$.

Split $y$ from low to high into blocks $A,B,C,D$ of lengths $k,k,H-3k,k$, with weights $a,b,c,d$. The shifted square has $L$ nonzero digits. The first $2k$ positions only see $A^2$ and $2AB$ with the appropriate shifts. At the other end retain $D^2$ and $2CD$. The omitted part is less than $3\cdot 3^{2(H-k)}$, allowing one extra trit for the incoming carry. Finally $2AD$ itself occupies at most $2k+1$ positions, irrespective of weight. These observations yield

$$m\le a(a+1)+2ab,\quad m\le d(d+1)+2cd,\quad L+2ad\le 2k+1+t(t+1).$$

Put $p=ad$. Multiplying the end inequalities by $d$ and $a$ respectively and adding gives $(a+d)(m+p)\le2p(t+1)$. For $m>0$ we have $p>0$, so $pU\ge(m+p)^2$. The last inequality above gives $U\ge3m+2p$. Now

$$U^2-4mU-m^2=4(pU-(m+p)^2)+(U-3m-2p)(U-m-2p)\ge0.$$

The case $m=0$ is immediate. The rational bound uses $72/17<2+\sqrt5$ and $L\le4m+13$.

## Lean and scope

Run `lake env bash /path/to/replay.sh` from a Mathlib project on Lean 4.33.1. Each run writes fresh compiled modules in a temporary directory. The proofs use only Mathlib and the files here.

* [Support.lean](Support.lean) proves the truncated weight estimates, adapting the author's earlier RootSupport recurrence and addition proof.
* [FourBlocks.lean](FourBlocks.lean) and [Density.lean](Density.lean) prove the estimates and the more general `DenseSquare.square_profile`, which also allows zeros in the output.
* [Shift.lean](Shift.lean) proves `DenseSquare.long_word` and `DenseSquare.first`. The endpoint argument adapts [HalfRuns.window_first](https://github.com/Magicalliuning/math-research-supplements/blob/8b02b5647b2a51313c7397333c8f1f2d97b34891/ternary-squares/lean/TernaryWindow.lean).
* [Regression.lean](Regression.lean) checks boundary cases. [Audit.lean](Audit.lean) prints the dependencies of all 30 named declarations.

[OEIS A402459](https://oeis.org/A402459) is due to Himesh Neupane. See the [upstream formulation](https://github.com/lefttosolve2/open-math-agents/blob/8801a801e62d83169d87051b9b64e03da7dc8434/reductions/oeis-a402459.R2.H1.R1.lean) and the [external factor and finite-range results](https://github.com/mn4wdrvvbk-concorde/A402459/tree/ba18fde84814e18ffcc3f0542fdcc0deacb94c39/factor-bounds). No priority or platform acceptance claim is made.
