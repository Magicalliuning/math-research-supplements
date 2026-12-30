# Uniform radical bounds for ternary square cuts

Liuning Peng (@Magicalliuning), 29 December 2026. OpenAI Codex assisted with the argument, Lean proofs and exposition.

## Consequences for A402459

Write a length $L$ ternary word in low-to-high order with digits in $\{0,1\}$ and final digit 1. Suppose the word represents $X=x^2$ and its digitwise increment represents $y^2$, so $2y^2+1=2X+3^L$. Take any $v$ with $3^v\mid x$. In [Uniform.lean](Uniform.lean), `RadicalCut.uniform` proves the following for every positive integer $m$ and all $L>C_m$, simultaneously for every word and all positions. The threshold depends only on $m$.

* $4mv<(m+2)L$. In particular the exponent of 3 in the original root is at most $(1/4+o(1))L$.
* A constant block of width $r$ starting at $s$ satisfies $2mr<(m+2)L$. If $3^{s+r}\nmid X$, one may replace $r$ by $r+v$.
* Suppose two blocks of width $r>0$, starting at $i$ and $i+d$ with $d>0$ and $i+d+r\le L$, agree or are digitwise complements. Overlap is allowed. Then

$$2mr<(m+2)L+2md,\qquad 4mr+2mi<(3m+2)L.$$

If $3^{i+d+r}\nmid X$, replace $r$ by $r+v$ in the first inequality and $i$ by $i+v$ in the second. In particular, on a segment with period or complement shift $d=o(L)$, its length $r+d$ is at most $(1/2+o(1))L$.

These are necessary conditions for [the long primitive word step](https://lefttosolve.com/p/oeis-a402459.R2.H1.R1.H2). They hold without a primitivity assumption, for both length parities and without order, carry, gcd or half-length return restrictions. They give no numerical cutoff. Short runs and short repeats can still pass every test here. The conjecture remains open in this work.

## One estimate for every cut

For $T=3^L$, take positive integers $A,B,q,z$ and nonnegative $s,r$ such that

$$s\le L,\quad B\le3^s,\quad q\le T,\quad z^2<T,\quad qz^2=3^{s+r}A\pm B.$$

[SquareCut.lean](SquareCut.lean) proves, uniformly with a threshold depending only on $m$,

$$(9\cdot3^r A)^m<T\operatorname{rad}(Aqz)^m.$$

Here the radical is the product of the distinct prime divisors. If $\operatorname{rad}(q)\le3\cdot3^d$ and $3^v\mid z$, [Geometry.lean](Geometry.lean) gives $2m(r+v)<(m+2)L+2md$.

To see why, order the endpoints $qz^2,3^{s+r}A$ as $a<c$. Thus $a+B=c\le2T^2$. Divide the triple by $g=\gcd(a,B)$ to get $i+j=h$. Then $g\operatorname{rad}(ijh)\le B\operatorname{rad}(ac)$. If $(27c)^m\ge T(B\operatorname{rad}(ac))^m$, squaring the resulting bound for the reduced triple gives

$$\operatorname{rad}(ijh)^{2m}\le 2\cdot27^{2m}h^{2m-1}.$$

Rational ABC bounds $h$ in terms of $m$ alone, whence $T\le(27h)^m$ is bounded. This proves [the primitive estimate](RadicalCut.lean). Use $\operatorname{rad}(ac)\le3\operatorname{rad}(Aqz)$ to get the displayed cut inequality.

For equal blocks use $q=3^d-1$, for complements use $q=2(3^d+1)$, and for constant blocks use $q=1,2$. [Match.lean](Match.lean) and [Anti.lean](Anti.lean) handle either sign of the offset. A zero offset is genuinely exceptional for one square. In the equal-block case it forces $3^{i+d+r}\mid X$, and for an initial zero run one also has a power $3^k$ dividing $X$. Now $3^k\mid2y^2+1$ for $k\le L$. [Window.lean](Window.lean) applies the same bound to the shifted root with offset 1. See [Checks.lean](Checks.lean) for the zero offset, both signs, overlaps and an arithmetic window failing the digit test.

## Scope and sources

The [original sequence](https://oeis.org/A402459) is by Himesh Neupane. The author's 13 December [cut](https://gist.github.com/Magicalliuning/575c514f121eecab98393d062f10fb35) and [constant-run](https://gist.github.com/Magicalliuning/ce62422502bd8a4bec74c59ba86ff119) arguments used an additional truncated Vojta hypothesis. This proof uses rational ABC alone and does not establish the stronger conditional bounds there. For comparison, [half-return blocks](../half-return-blocks/) gives a stronger repeat exclusion with a return hypothesis. See also [mn4wdrvvbk-concorde's work](https://github.com/mn4wdrvvbk-concorde/A402459/tree/ba18fde84814e18ffcc3f0542fdcc0deacb94c39/factor-bounds) on restricted carries. No priority, peer review or platform acceptance is claimed.

[PowerABC.lean](PowerABC.lean) is reused from [abc-chords](../abc-chords/). It applies the rational reduction and finite obstruction from [OpenAI group 383](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/383.md), via [Steven Kearney's port](https://github.com/steven-khimba/palomar936) in the [pinned short-order project](https://github.com/Magicalliuning/a402459-short-order-abc/tree/67241a264059f0b31b31664fccd2479cd5b874c7).

## Replay

From a separate checkout of the pinned project with Lean 4.35.0-rc2 and Mathlib at `065356127b1dc0016f66b7283ce0ce2c4055aa55`, run

```sh
lake exe cache get
lake build OAI.NumberTheory.ABC.FiniteObstruction OAI.NumberTheory.ABC.Rational.Reduction
lake env bash /absolute/path/to/radical-cuts/replay.sh
```

The author-side check used the compiled OAI dependency. All ten files here were built from source in a fresh directory. The replay checks 44 axiom reports including the two external proof declarations, allowing only propext, Classical.choice and Quot.sound.
