# How far apart can two shifted ternary squares be?

Liuning Peng (@Magicalliuning), 30 December 2026. OpenAI Codex assisted with the proofs, computations and exposition.

Let a word of length $L$ have ternary digits 0 and 1 and leading digit 1. Suppose adding one to each digit gives $Y=z^2$. This includes every possible counterexample to Himesh Neupane's [OEIS A402459](https://oeis.org/A402459). **The original word need not be a square or primitive.** All indices are counted from zero at the units end. The lists in [Blocks.lean](Blocks.lean) have the units digit first.

## A single word

* If the low $k$ trits form a square $y^2$, with $0<k<L$, then $3k\le L+2$ or $L=2k$ and $z+y=3^k$. In fact this only needs all trits of $Y$ to be nonzero and $Y<3^L$. The exception occurs at $L=14$, $k=7$, $z=2144$, $y=43$.
* Delete the low $2s$ trits, with $0<3s\le L$. Neither the remaining integer nor that integer plus one is a square. For arbitrary nonzero trits without the leading 2 condition, the only possibility is $L=3s$, $2a^2+1=3^s$, $z=a(3^s+1)$. For example $s=2$, $a=2$ gives $400=(112211)_3$.
* For $0<s\le L-4$ and every natural number $a$, there is a quantitative exclusion
  $$\left|Y-3^{2s}a^2\right|^2\ge3^{L+s}.$$

The combined list theorem `word_blocks` assumes $L\ge6$. The number-theoretic lemmas `suffix`, `front`, `canonical_front` and `distance` have their individual hypotheses. Neither numerical example is claimed to be a pair of squares solving A402459.

## Two words, including arbitrary contiguous deletions

Let $6\le J<L$, with $L=J+2s$. Consider two such shifted squares. If they agree in their low $k$ trits or in their high $r$ trits, respectively, then

$$4k\le L+J+2,\qquad 4r<L+J.$$

The two bounds apply separately. Equal digits here can equivalently be tested before adding one. The high comparison only requires that the shorter block come from a square of the indicated scale. See `common_low` and `common_high`.

Suppose deleting any single block of $2s>0$ trits leaves a word of the same type, with $k$ trits below the deletion and $r$ above it. Then

$$s\ge2,\qquad r<k+s,\qquad k\le r+s+1.$$

Thus deleting two consecutive trits never works, even at an end. The list theorem `deletion` includes both empty-end cases. For longer deletions this is a necessary condition. It does not assert the existence of any shorter square. In particular the [long primitive word step](https://lefttosolve.com/p/oeis-a402459.R2.H1.R1.H2) is still open.

## Proof

Write $P=3^s$. Nonzero trits imply $2(Y\bmod P)+1\ge P$. The leading trit 2 gives $6Y+3\ge5\cdot3^L$. If $b=|z-aP|$, then $b^2\equiv Y\pmod P$, so $3b^2\ge P$. Put $T=3^L$ and $c=|Y-(aP)^2|$. If $c^2<PT$ and $81P\le T$, then $9c<T$. Since $9\mid T$, $9c+9\le T$. The identity

$$(z+aP)^2=2Y+2(aP)^2-b^2\ge 4Y-3c\ge3T$$

contradicts $c^2=b^2(z+aP)^2<PT$. Matching leading blocks puts the scaled short square in the same interval of width $3^{L-r}$, giving $2(L-r)>L+s$. At the critical scale $L=3s$ the separate argument `front` also handles a missing leading 2. For the lower adjacent square, $z=aP+b$ implies $2ab<P$ with both $2a^2,2b^2\ge P-1$. This forces $a=b$ and $2a^2=P-1$. For the upper adjacent square, $z=aP-b$, use the low $2s$ trits to get $2abP\le P^2+1$, incompatible with $2a^2>P$ and $2b^2\ge P-1$.

For the low trits, write $y$ for the smaller root. The roots are congruent up to sign modulo $3^k$. For the positive sign, expanding $(z-y)^2$ and using the low $2k$ digits gives $3^{2k}+2y^2\le4yz+1$. For the negative sign, if $2k<L$ and $2yz+y^2\le3^{2k}$, the quotient $(z+y)/3^k$ must be divisible by 3. Otherwise the digit of $Y$ at $2k$ would be 0. The same lift repeats until the size bound holds or $z+y=3^{L/2}$ with $L$ even. For an exact suffix square $y^2<3^k$, this last equality forces $k=L/2$, because the low half equals $y^2$ and has no zero digits. For two full words of the same parity, the reflection is impossible by the author's [earlier missing-digit test](../closed-suffix/).

For deletion of two trits, put $Q=3^{\lfloor J/2\rfloor}$. The two inequalities give $J<2k+1$ and $2k\le J+2$. For odd $J$, the sum and difference of the roots lie strictly between consecutive multiples of $Q$, contradicting the sign condition. For even $J$ the only possibility is $z-y=2Q$ and $k=J/2$. But $z\ge3y+2$, and $y>0.9Q$ implies $z^2-(3y)^2\ge9Q$, impossible for matching high blocks.

## Sources and replay

The low-trit estimates adapt the author's earlier 20–22 December work on zero runs and internal runs of twos. The list lemmas and reflection argument reuse [closed-suffix](../closed-suffix/) and [the parity reduction](https://github.com/lefttosolve2/open-math-agents/pull/407195). The estimates above concern deletion and proximity to squares, independently of the digit-search ranges in [the 25 December report by mn4wdrvvbk-concorde](https://github.com/mn4wdrvvbk-concorde/A402459/tree/ba18fde84814e18ffcc3f0542fdcc0deacb94c39). No priority claim is made.

Run `lake env bash /absolute/path/to/replay.sh` in a Lean 4.33.1 Mathlib project. This builds the single source from scratch and checks the reported axioms. The final examples test the exceptional midpoint, the prefix equality case and a genuine arithmetic window with a zero trit.
