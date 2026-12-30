# A one-sided rational ascent criterion on the true A402155 orbit

Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6), 30 December 2026. Apache-2.0. The earlier energy and Cesàro estimates also used Antigravity (Gemini).

## The equivalence

For $k\ge2$, read the actual arrows immediately after landing $n$ in the rectangle $[-2k,2k]\times[1,2k]$. Use the initial state at zero. At site $(x,y)$ put $Y=y-1$, and let $r$ denote the **next** departure direction, $0$ south, $1$ east, $2$ north, $3$ west. Define the **rational** observation
$$
P_k(n)=\sum_{x=-2k}^{2k}\sum_{y=1}^{2k}
\frac{[r\in\{1,2\}](x^2-Y^2)+[r\in\{2,3\}]\,2xY}{(x^2+Y^2)^2},
$$
with the central cell set to zero. These are the [OEIS](https://oeis.org/A402155) stopping times. The observation uses no landing counts or hitting probabilities.

[OrbitLift.lean](OrbitLift.lean), `RotorAscent.one_sided`, proves that [R1.H4](https://lefttosolve.com/p/oeis-a402155.R1.H4) is equivalent to the following single assertion.

> There is a positive integer $L$ such that for **every** integer $k\ge2$, in the one interval $[4Lk^2,4(L+1)k^2]$ there are no times $t_0<\cdots<t_L$ satisfying $P_k(t_{i+1})\ge P_k(t_i)+1$ for every $i<L$.

In particular a refutation would have to produce such a subsequence for **each** positive integer $L$, allowing $k$ to depend on $L$. A long example at one scale does not suffice. The ascent exclusion remains open.

Write $f(n)=\pi(c(n,0)-nq(0))$. The finite-window estimate in [Horizon.md](Horizon.md) compares a drop of $f$ with a rise of $P_k$ up to a constant independent of $k$ and of the starting time. The signed Cesàro bound in [Capacity.lean](Capacity.lean) and bounded single steps let us apply [the general ascent lemma](Ascent.md). [Transfer.lean](Transfer.lean) handles all fixed sites, with site-dependent constants. These inputs are proved in Lean.

## An independent check of the seam

[Fold.lean](Fold.lean) gives a separate two-sheet formulation related to [Ho2ru's note 2744167](https://lefttosolve.com/api/desk/board?problem=oeis-a402155&since=2744166). For every compact integer optimizer $u$ and any enclosing box, take the folded potential $p(i,j)=u(i,j+1)+u(-i-1,j+1)$ and the difference $q(i,j)=Z(-j-2,i)-Z(j,i)$ of canonical stream values. The letter $q$ in this paragraph denotes the folded field only. With $H$ the drop to the east and $V$ the drop to the south, these fields satisfy
$$
|Hp(i,j)-Hq(j,i)|\le1,\qquad
0\le n[(i,j)=(0,0)]-Vp(i,j)-Vq(j,i)\le2 .
$$
At the seam, $2(c(n,0)+c(n,-1))-n-(p-q)(0,0)$ lies in $[0,2]$. Subtracting the two sheets yields weaker inequalities on $p-q$. The complete coupled conditions have been retained.

## Reproduction

Use the dependencies of [Horizon.md](Horizon.md) and [Ascent.md](Ascent.md), including WorkCheck.lean. In the same Lean 4.33.1 and Mathlib environment run
```sh
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for m in Matching Primitive Scalar Optimal GreenGrad LogBound LogBoundAll Capacity Ascent OrbitLift Fold
do lean -j1 -o "$m.olean" "$m.lean"
done'
```
[OneSided.txt](OneSided.txt) reports the two new module checks with only the standard axioms, independent of platform review. Prior sources and credits are in the linked modules.
