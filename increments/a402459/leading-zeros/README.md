# A power bound for zeros in the high half of an even ternary word

Liuning Peng (@Magicalliuning), 29 December 2026. OpenAI Codex assisted with the argument, Lean proofs, checks and text.

Let a binary-digit ternary word of length $2n>0$ become a square after every digit is increased by one. Let $w$ count the zeros in its **high half alone**. Suppose the first $b$ digits from the most significant end are all 1, with $b\le n$.

For every integer $j\ge 0$ such that $(j+2)b\ge n$, we have

$$n\le C_j(w+1)^{d_j},\qquad d_j=3\cdot2^{j+2^{j+1}-2}.$$

The constants $C_j$ are explicit positive integers independent of the word. Thus any fixed positive lower bound on $b/n$ gives a power-law lower bound on $w$. For instance $3b\ge n$ gives $n\le C_1(w+1)^{24}$. The constants grow very rapidly. [PolynomialBound.lean](PolynomialBound.lean) proves the inequality with recursive exponents and constants, and [LeadingZeros.lean](LeadingZeros.lean) proves a tighter recursive bound. The displayed degree follows by solving the elementary recurrence for `exponent`.

The input need not itself be a square. No restriction is placed on the carry between halves, the period, or the common factor of the roots. This applies to an even-length part of the [A402459 long primitive word step](https://lefttosolve.com/p/oeis-a402459.R2.H1.R1.H2). It leaves candidates with many high zeros, or a short leading run, unresolved.

## Argument

Write $T=3^n$ and write the shifted square as $y^2=T^2-1-B-TA$. Here $A$ and $B$ are the ternary values of the complemented upper and lower blocks, and $s_n(A)=w$, where $s_k$ is the ordinary digit sum of the lowest $k$ trits. Put $u=T-y$. The lowest $n$ digits of $u^2$ are all nonzero. Also

$$2u\le T,\quad AT+u^2\le 2Tu\le (A+1)T+u^2,\quad u\le A+1\le 3^{n-b}.$$

In particular $u^{j+2}\le T^{j+1}$. This last condition suffices for the approximation argument.

**Scaling the root.** For every $r\ge0$, if $s_n(2^{r+1}u)\le d$, then $n\le\operatorname{cap}(r,d)$ with a polynomial in $d$ of degree $3\cdot2^r$. The base case uses [our earlier prefix argument](../cubic-prefix/README.md). The induction needs control of odd quotients when multiplying a square by $4^{r+2}$. Write $M=8\cdot4^r$, $k=6\cdot4^r$. Then $3^k>2M$ and $3^k\equiv1+M\pmod{2M}$.

Suppose a block of $2k$ zeros starts with an odd incoming carry in multiplication by $2M$. After each group of $k$ digits the outgoing carry lies in $[M,2M)$, since every input digit is nonzero. Both outgoing carries are odd. They must differ by $M$ modulo $2M$, which is impossible in this interval. Thus whole zero blocks contribute no odd quotients. Summing over blocks and using the parity estimate on the square yields [shrink and scaled](Scaling.lean). See [DyadicRun.lean](DyadicRun.lean) and [DyadicCost.lean](DyadicCost.lean) for the carry argument.

**Removing the carry from the bound.** Start with $(P,D)=(A,2)$ at index zero and iterate

$$(P,D)\longmapsto (ATD^2+P^2,\;2TD^2).$$

At index $j$ we have $P\le Du\le P+D+Du^{j+2}/T^{j+1}$, so $0\le Du-P\le2D$ under the power condition. Write $D=3^s2^{r+1}$, with $r=2^{j+1}-2$. Divide by $3^s$ and round down. The integer $2^{r+1}u$ exceeds $\lfloor P/3^s\rfloor$ by at most $2\cdot2^{r+1}$. The ordinary digit sum of $P$ is bounded by a polynomial of degree $2^j$ in $w$ by subadditivity and submultiplicativity. Composing with the scaling bound proves the claim. The integer estimates are in [Iterate.lean](Iterate.lean) and [UpperBound.lean](UpperBound.lean).

## Context and replay

[OEIS A402459](https://oeis.org/A402459) is due to Himesh Neupane. The parity method builds on the [zero-carry counts of mn4wdrvvbk-concorde](https://github.com/mn4wdrvvbk-concorde/A402459/blob/ba18fde84814e18ffcc3f0542fdcc0deacb94c39/zero-carry/real/Counts.md). Their [separate work on repeated blocks](https://github.com/mn4wdrvvbk-concorde/A402459/blob/ba18fde84814e18ffcc3f0542fdcc0deacb94c39/factor-bounds/Repetitions.md) discusses extensions to subexponential carries. Here the bound is effective, and the hypothesis concerns the original leading run. No claim of priority or platform acceptance is made.

Use Lean 4.33.1 with Mathlib. Keep `cubic-prefix` and this folder side by side and run `lake env bash /path/to/replay.sh`. The script builds the four dependencies and the new files in fresh temporary storage. [TestLeading.lean](TestLeading.lean) checks degrees, a positive carry and an actual word shift. [LeadAudit.lean](LeadAudit.lean) prints the axiom dependencies of 86 declarations including the imported lemmas.
