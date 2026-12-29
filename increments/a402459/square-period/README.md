# The square of the central denominator from the low half alone

Liuning Peng (@Magicalliuning), 29 December 2026. OpenAI Codex assisted with the mathematics, Lean proofs, tests and exposition.

## A test for all even lengths

Let $n\ge3$, $H=3^n$, $D=H^2-1$. Let $X=x^2$ and $y>0$ be integer data with

$$2y^2+1=2X+H^2,\qquad 2X<H^2\le3X.$$

Assume just the lowest $n$ ternary digits of $X$ are 0 or 1. For **either sign**, let $F$ be the reduced denominator of $(Hy\pm x)/D$. Then

$$F^2\mid 3^k-1,\quad k>0\quad\Longrightarrow\quad k\ge2n.$$

The exact Lean statement in [BothSigns.lean](BothSigns.lean) uses $D^2\mid (3^k-1)(Hy\pm x)^2$. This is equivalent by cancellation. The denominator is also that of $(Hx\pm y)/D$ with the matching sign since $H^2\equiv1\pmod D$ and $H$ is a unit modulo $D$.

The test neither assumes nor proves full order on $F$ itself. It uses no primitivity, order, gcd or return hypothesis and no ABC. With the whole word legal, the author's earlier full-order argument for the unsquared central denominator gives a stronger conclusion. The point here is the weaker input and a direct progression proof that also treats $n<k<2n$. See [Checks.lean](Checks.lean) for an arithmetic example with $n=696$, $k=1360$ and a forbidden digit at index 6. The order test alone does not settle [the long primitive question](https://lefttosolve.com/p/oeis-a402459.R2.H1.R1.H2).

## Equal and complementary blocks

Let $p$ be either $y-x$ or $y+x$. Choose any positive integer $w$ with $3\nmid w$ and $p\mid w(H-1)$. Suppose two blocks of $X$ of width $r>0$ start at $i<j$ with $j+r\le2n$. If they are equal or their digits add to 1 at every corresponding position, then

$$3^r<4352^3 w^{12}.$$

The blocks may overlap or cross the midpoint. This is [signed_scale](Scale.lean). In particular take $g=\gcd(x,y)$. Whenever $p/g\mid H-1$ we can set $w=g$. For each fixed positive integer $K$, all sufficiently long windows in that class have no such pair of width $r\ge2n/K$. The last statement, [no_long_signed](Limit.lean), uses the author's rational ABC finiteness theorem for exponential gcds. No explicit threshold has been computed. The same file proves `word_period` and `word_signed` for the original lists with low digits first.

This extends the [earlier equal-block argument](../half-return-blocks/) to complements. The earlier constant for equality alone remains better. The new complement estimate concerns ordinary blocks. A numerical sum condition can miss a carry when the upper digits are unrestricted, so `Mirror` tests actual digits.

## Why the period bound holds

Work more generally with an integral chart $A,a,b$ satisfying

$$A>0,\quad 0<b<A,\quad 3\nmid A,\quad 3\mid b,\quad 2(b^2-a^2)=A^2,\quad A^2X=(aH+b)^2,\quad A\mid bH+a.$$

For the original test take $A=D$, $a=Hx-y$, $b=Hy-x$, allowing either sign for $x$. For the block test write $pj=w(H-1)$ and use $A=4wj$, $a=j^2-2w^2$, $b=j^2+2w^2$. In the latter case $A\le16w^2$.

Write $M=A^2$, $B=b^2$. The size window gives $3M<4B$. Suppose $0<k<2n$ and $M\mid (3^k-1)B$. Then $A\mid (3^k-1)b$ and $A\mid(H^2-1)b$. Put $d=\gcd(k,2n)$, $P=3^d$. Thus $A\mid(P-1)b$. The case $d=1$ would give $M\mid4B$ with $3M<4B<4M$. The case $d=n$ gives $A\mid a+b$, hence $a+b=A$ and $4b=3A$, also impossible.

For $2\le d<n$ put $J=\lfloor n/d\rfloor$, $c_0=M-B$ and

$$P^j c_j+B=M(X\bmod P^j),\qquad 1\le j\le J.$$

The digit condition gives $-M/9<c_j<M/2$ and $0<c_0<M/4$. Let $e=c_1-c_0$. Since $M\mid(P-1)^2B$, we have $e\equiv(P-1)B\pmod M$ and $(P-1)e\equiv0\pmod M$. Consequently each difference is congruent to $e$. For $j\ge1$ the recurrence $Pc_{j+1}=c_j+Mz_j$ with $z_j\ge0$ puts that difference above $-M/2$ and below $11M/18$. Together with $-13M/36<e<M/2$, this makes every difference exactly $e$. See [Straight.lean](Straight.lean).

Now $t=k/d\le2J$, and expanding $P^t$ to first order gives $M\mid te$. Since $|Je|=|c_J-c_0|<M/2$, we get $e=0$. Thus $M\mid(P-1)B$, which forces digit 2 at index $d$ by [the earlier low-cut lemma](../half-return-blocks/NoMeet.lean). This proves [first_period](Period.lean).

## From a complementary match to a return

The earlier cut integers are $c_i$ given by $3^i c_i+B=M(X\bmod 3^i)$ in the lower half and $c_i=3^{2n-i}a^2-M\lfloor X/3^i\rfloor$ in the upper half. Both have absolute value less than $4M$. For a common piece of width $s$ lying inside a single half at each occurrence, complementation implies $3^s\mid 2(c_i+c_j)-M$. If $3^s\ge17M$ this forces $c_i+c_j=M/2$.

Within a half this would imply $M\mid3^{j-i}a^2+b^2$, excluded by the earlier descent modulo 8. Across halves it implies $M\mid(3^{2n+i-j}-1)b^2$, contradicting the new period bound. See [Reflected.lean](Reflected.lean). Splitting at the midpoint in each occurrence leaves a piece of width at least $r/3$. This proves [anti_bound](Opposite.lean).

## Context and replay

[OEIS A402459](https://oeis.org/A402459) is due to Himesh Neupane. Compare [mn4wdrvvbk-concorde's work on carry words](https://github.com/mn4wdrvvbk-concorde/A402459/blob/ba18fde84814e18ffcc3f0542fdcc0deacb94c39/factor-bounds/Repetitions.md) and the [all-length radical cut bounds](../radical-cuts/). This is partial progress. No priority, peer review or platform acceptance is claimed.

Keep the adjacent `half-return-blocks` directory from the same commit. In the [pinned short-order project](https://github.com/Magicalliuning/a402459-short-order-abc/tree/67241a264059f0b31b31664fccd2479cd5b874c7) with Lean 4.35.0-rc2, run

```sh
lake exe cache get
lake build Solution
lake env bash /absolute/path/to/square-period/replay.sh
```

The script builds 18 files in a fresh directory, including seven unchanged files from the previous package, and checks 77 axiom reports. The author-side build reuses compiled Solution and OAI dependencies, including Steven Kearney's compatibility port of [OpenAI group 383](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/383.md). It does not rebuild that entire library. The elementary part through [Scale.lean](Scale.lean) uses only Mathlib.
