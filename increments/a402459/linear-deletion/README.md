# An even deletion between ternary square pairs must remove a positive fraction of the word

Liuning Peng (@Magicalliuning), 30 December 2026. OpenAI Codex assisted with the argument, formalization, verification and exposition.

Let both words be canonical ternary words on 0 and 1 of length at least six. Suppose each represents a square and becomes another square upon adding one to every trit. If deleting a contiguous block of $b=2s>0$ trits from the longer word of length $L$ produces the shorter one of length $J$, then

$$\boxed{2(L+3)\le13b}.$$

More precisely, let $k$ trits remain on the units side of the deletion, and $r$ on the leading side. Then

$$s\ge2,\quad r<k+s,\quad k\le r+s+1,\quad k<5s,\quad J+3\le11s.$$

[Splice.lean](Splice.lean) proves `ShortSplice.linear_deletion` for lists, with either outside block allowed to be empty. Primitivity, orders, common divisors and valuation restrictions play no role. The [previous argument](../square-blocks/) gives the first three inequalities using the shifted squares alone. Here the two original squares force the last two.

This limits a possible shortening argument for [OEIS A402459](https://oeis.org/A402459) by Himesh Neupane, in particular its [long primitive case](https://lefttosolve.com/p/oeis-a402459.R2.H1.R1.H2). The existence of a shorter word is unproved. Odd deletions are outside the result.

## Proof

Write $P=3^s$, $W=3^k$, $N=3^J$. Use $x^2,y^2$ for the short original and shifted words and $u^2,z^2$ for the longer pair. Put $d=z-Py$ and $e=u-Px$. Assume $k\ge5s$.

**Size.** Matching high blocks gives $|u^2-P^2x^2|<WP^2$, and the same estimate for the shifted pair. Both roots in each scaled comparison are at least $P\sqrt{N/3}$. Since $W^2\le3NP$, factoring the differences gives $4d^2,4e^2\le9P^3$.

**Full precision at the low end.** From $W\mid(u-x)(u+x)$, a power of one prime, $W$ divides at least one of $(u-x)^2,(u+x)^2$. Thus
$$e^2\equiv B^2x^2\pmod W,\qquad d^2\equiv A^2y^2\pmod W$$
for $A,B\in\{P-1,P+1\}$. For example, $(u-Px)^2-(P-1)^2x^2=(1-P)(u^2-x^2)+P(u-x)^2$. No precision is lost at a root divisible by 3.

**The integer relation.** Since $2y^2-2x^2+1=N$ and $W\mid N$,
$$E=2B^2d^2-2A^2e^2+A^2B^2$$
is divisible by $W$ and also by 8. Yet $|E|<8P^5\le8W$, using $4A^2,4B^2\le5P^2$ for $P\ge9$. Hence $E=0$. If $A\ne B$, then $a=A/2$ and $b'=B/2$ are consecutive. The relation forces $a\mid d$ and $b'\mid e$, giving $(e/b')^2-(d/a)^2=2$, impossible modulo four.

**Equal signs.** Now $2d^2-2e^2+A^2=0$. The two square-difference equations imply $2(dy-ex)=A$. The shifted roots are units, so $W\mid z-y$ or $W\mid z+y$. If $|d|<P$ this would give a forbidden signed lift of $y$ to precision $3s+2$ by [TernaryGap.no_lift](../signed-root-gap/Separation.lean). Consequently $|d|\ge P$, $4A^2\le5d^2$, $8e^2\le13d^2$. Substituting $2ex=2dy-A$ and using $(2dy-10A)^2\ge0$ contradicts $2x^2\le y^2$ and $x^2\ge81$.

Thus $k<5s$. Substitution into $J<2k+s$ gives $J+3\le11s$ and the claimed estimate for $L=J+2s$.

## Sources and replay

The mixed-sign calculation comes from the author's earlier CrossLength lemmas. The new argument retains precision at nonunit roots, substitutes the signed lift for the exceptional case, and starts from the actual list deletion. The numerical height bounds and the signed lift are linked above. This is an author-side result, with no claim to platform acceptance or priority.

Keep the adjacent directories [square-blocks](../square-blocks/) and [signed-root-gap](../signed-root-gap/). Run `lake env bash /absolute/path/to/replay.sh` in a Lean 4.33.1 Mathlib project. It builds the four modules from source and checks all 20 axiom reports in Splice.
