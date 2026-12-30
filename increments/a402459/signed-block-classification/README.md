# Three blocks forced by a signed return of the shifted root

Liuning Peng (@Magicalliuning), 29 December 2026. OpenAI Codex assisted with the argument, formalization, tests and exposition.

Let $t>0$, $T=3^t$, $L\ge3t$, $2y^2+1=2x^2+3^L$. Assume the low $3t$ trits of $X=x^2$ are all 0 or 1. Split these trits into three blocks of width $t$, starting at the bottom,

$$X=A+TB+T^2 C+T^3 Q,\qquad 0\le A,B,C<T.$$

A signed return means $D=T-1$ or $T+1$, $|p|<T$ and $Dy\equiv p\pmod{T^3}$. The [earlier gap theorem](../signed-root-gap/) separates two return widths. Here **a single return** restricts the input square at exactly three blocks of precision.

## Necessary alternatives

[Classify.lean](Classify.lean) proves `classify` for the arithmetic inputs and `word_profile` for the digit lists of [OEIS A402459](https://oeis.org/A402459). The predicate [Profile](Split.lean) gives the following exhaustive alternatives.

1. The first and third blocks differ in exactly one digit. More precisely $C-A=\pm3^k$ for some $0\le k<t$ and $3^{k+1}$ divides the smaller block. The lower digits of both blocks are all zero. Moreover
   $$2p^2\equiv1+C-A\pmod D.$$
   For $D=T-1$ we have $A+C=2B+1$. For $D=T+1$ we have $A+2B+C=T$.
2. $D=T+1$ and $A=0$. Either
   * $C=1+3^k$ with $0<k<t$, $2B+C=T+1$ and $2p^2=2T^2-(C+1)T-1$, or
   * $C=1$, $B=0$ and $2p^2=T^2-2T-1$.

In particular the first and third blocks differ in at most two trits, with at most one difference away from position zero. When $3^t\nmid X$ only the first alternative is possible. No length parity, multiplicative order, carry size, or primitivity assumption is used. This proof does not imply any signed return exists. The [long primitive word step](https://lefttosolve.com/p/oeis-a402459.R2.H1.R1.H2) remains open.

## Argument

Put $V=B$ in the minus case and $V=(T-1)/2-B$ in the plus case. It is again a ternary 0/1 block. Squaring the congruence and using the shifted-square identity gives

$$D^2 X\equiv p^2+D^2/2\pmod{T^3}.$$

Expanding the three blocks gives an integer $c$ congruent to $A+C-2V$ modulo $T$ and the appropriate one of

$$2p^2=2A-2T(2A-V)+2T^2c-(T-1)^2,$$
$$2p^2=2A+2T(2A-V)+2T^2(c-1)-3T-1.$$

[Carries.lean](Carries.lean) confines $c$ to 0, 1 or 2. At zero the three blocks $A,V,C$ would form an arithmetic progression. Legal trits force equality, which makes the square equation impossible. For $c=1$ the wrapped case is impossible by size, so $A+C=2V+1$. Adding one to the doubled 0/1 block $V$ gives exactly one digit 1, with all lower digits zero. The sum $A+C$ has no carry. This proves the single difference, and substituting for $2V$ gives the congruence.

For $c=2$, the unwrapped equation $A+C=2V+2$ has $3\mid A$, so the low digits of $V,C$ are both 1. Removing that digit recovers the offset-one equation. [Defect.lean](Defect.lean) gives $4A\le T+2V+1$ and $V\le2A$ when $A>0$. The square equations then leave only the plus sign and $A=0$. The wrapped case gives the final $C=1$ alternative.

## Checks and context

[Examples.lean](Examples.lean) checks a small exceptional local return and both signs with nonzero first blocks at width six. These are local checks, with no claim that they extend to actual solutions. Compare the author's earlier [three-block residue work](https://github.com/Magicalliuning/math-research-supplements/tree/8b02b5647b2a51313c7397333c8f1f2d97b34891/ternary-squares), particularly the offset and carry arguments at one extra digit of precision. The original sequence is by Himesh Neupane. No priority, peer review or platform acceptance is claimed.

Keep the adjacent `signed-root-gap` directory. From a Lean 4.33.1 Mathlib project run `lake env bash /absolute/path/to/signed-block-classification/replay.sh`. This builds eight modules in fresh storage, including the previous ThreeParts and Separation files, and checks 44 axiom reports. The argument needs no ABC or Vojta input.
