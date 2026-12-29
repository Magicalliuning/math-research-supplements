# A one-third threshold for the two roots in A402459

Liuning Peng (@Magicalliuning), 29 December 2026. OpenAI Codex assisted with the proof, formalization, tests and writing.

Let $T=3^L$. An arithmetic window consists of integers $x,y$ with $y>0$, $y^2<T$ and $2y^2+1=2x^2+T$. The original root may have either sign. This includes all candidates for the [A402459 long primitive word step](https://lefttosolve.com/p/oeis-a402459.R2.H1.R1.H2) and many windows with forbidden digits.

**Determinant bound.** For every integer $m\ge1$ there exists $C_m$ such that for every $L>C_m$, any two windows $(x,y),(z,w)$ of length $L$ with nonzero $J=xw-zy$ satisfy

$$3^k\mid J\quad\Longrightarrow\quad (2\cdot3^{3k})^{m+1}<3^L|J|^{m+1}.$$

The threshold depends only on $m$. The proof uses rational ABC. No digit, parity, primitivity, order or common-factor restriction is needed.

## What the bound determines

Fix $m\ge1$. For sufficiently large $L$ let $3k(m+1)\ge(m+2)L$. The coefficient of $L$ in this threshold for $k$ is $1/3+1/(3(m+1))$.

* The residue of $xy^{-1}$ modulo $3^k$ determines the signed pair. So does the residue of $y-x$.
* The residue of $x$ alone determines $x^2,y$. Knowing the low $k+v$ trits of $x^2$ suffices if $3^{v+1}\nmid x$. For $3\mid x$ and $9\nmid x$ this costs just one additional digit. See [word_unique](WordResult.lean).
* For positive roots with $3x^2,3z^2\ge T$ and $|x^2-z^2|\le3^j$, equality of the two factor residues $y-x,w-z$ suffices under the weaker threshold $L+j(m+1)\le3k(m+1)$. This is [trade](ScaleTrade.lean).
* For the [signed return test](../signed-root-gap/README.md), fixing the multiplier $D$, signed remainder $p$ and width $t$ fixes the shifted root and the original square whenever $9t(m+1)\ge(m+2)L+3v(m+1)$ and $3^{v+1}\nmid x$. [same_return](Returns.lean) only requires $3\nmid D$ and $Dy,Dw\equiv p\pmod{3^{3t}}$. In particular this applies with $D=3^t\pm1$.

The result is a uniqueness theorem. It leaves open whether even one candidate can pass all tests. No explicit numerical cutoff is computed.

## Why ordinary ABC suffices

Put $R=(T-1)/2$, $P=yw-xz$, $A=P-R$, $B=P+R$. By [Chord.lean](Chord.lean),

$$AB=J^2,\qquad B+1=A+T,\qquad 1<A<B<2T.$$

The strict $A>1$ uses $2A=(x-z)^2-(y-w)^2$, since two integer squares cannot differ by 2. For $S=3^k$ dividing $J$, $S^2$ divides one of $A,B$, as $3\nmid B-A$. The size bound forces $S^2\mid T$. If $S^2\mid A$, take $(a,c)=(B,B+1)$, otherwise take $(a,c)=(A-1,A)$.

In either case $a+1=c$. One member is divisible by $S^2$, and the other divides $(J/S)^2$. Thus

$$S^2\le c\le3T,\qquad S^3\operatorname{rad}(ac)\le3|J|c.$$

If the claimed strict determinant inequality fails, raising the last estimate to the power $m+1$ yields $\operatorname{rad}(ac)^{m+1}\le3\cdot6^{m+1}c^m$. Rational ABC bounds $c$ uniformly. Then $T\le(2c^2)^{m+1}$, so $L$ is bounded too. See [Compression.lean](Compression.lean) and [GapBound.lean](GapBound.lean). Since $|J|<2T$, the one-third threshold forces $J=0$, hence equality of the two signed pairs.

## Input and scope

The dependency is [OpenAI's rational ABC](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/383.md) via Steven Kearney's [Lean 4.35.0-rc2 port](https://github.com/steven-khimba/palomar936) as pinned in the author's [short-order package](https://github.com/Magicalliuning/a402459-short-order-abc/tree/67241a264059f0b31b31664fccd2479cd5b874c7). [PowerABC.lean](PowerABC.lean) adapts the power-form estimates there and calls the proof declarations `OAI.NumberTheory.ABC.Rational.reduction` and `OAI.NumberTheory.ABC.finite_obstruction`.

Using adjacent integers avoids an exceptional polynomial or a geometric exceptional locus. For the original four coordinates $(2x^2,T,-2y^2,-1)$ the last coordinate makes the tuple primitive, but even the elementary radical majorant $6xy$ already dominates its height before taking logs. See [raw_height](Returns.lean). The older [conditional cut argument](https://gist.github.com/Magicalliuning/575c514f121eecab98393d062f10fb35) and the [multiplicity study in a restricted carry range](https://github.com/mn4wdrvvbk-concorde/A402459/blob/ba18fde84814e18ffcc3f0542fdcc0deacb94c39/factor-bounds/Multiplicite.md) address different conclusions. No priority, peer-review or Left to Solve acceptance claim is made.

## Replay

Use a separate checkout of the pinned short-order package linked above. From that checkout with its pinned Lean and Mathlib, run

```sh
lake exe cache get
lake build OAI.NumberTheory.ABC.FiniteObstruction OAI.NumberTheory.ABC.Rational.Reduction
lake env bash /absolute/path/to/abc-chords/replay.sh
```

The replay builds all eleven files here from source and checks 40 axiom reports, including the two imported proof declarations. The local run used the compiled OAI dependency, with fresh outputs for every file here. It did not rebuild the entire upstream library. See [Checks.lean](Checks.lean) for boundary cases. Source problem [OEIS A402459](https://oeis.org/A402459) is by Himesh Neupane.
