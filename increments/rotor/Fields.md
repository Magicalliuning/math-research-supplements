# Only two small integer fields are needed for the angular test

Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6), 30 December 2026. Apache-2.0.

This continues the [exact triangle](Triangle.md) and the [terminal-arrow criterion](Direction.md). The uniform cancellation estimate is still open.

## Automatic integrality

In [RealLift.lean](RealLift.lean) replace the integer potential $v$ throughout the triangle by a real potential. Keep $d,t$ integer with the same local constraints. Every such $v$ is automatically integral. The equation at height $y+1$ solves for $v(x,y)$ with integer coefficients, and rows above the triangle vanish. Hence the real system has exactly the original solutions after casting, with the same entire bottom response. The theorem `RotorGrid.existential_test` retains just one chosen solution per $n$. No rounding of $v$ is needed. The small fields are still discrete.

## Direct test on the small fields

Take $X=x-m$, $Y=y-1$. For every feasible grid solution form
$$
V_m(d,t)=\sum_{(x,y)}\frac{d(x,y)(X^2-Y^2)+2t(x,y)XY}{\pi(X^2+Y^2)^2}
$$
with zero contribution at $(m,1)$. [FieldMode.lean](FieldMode.lean) proves the bounds
$$
|c(n,m)-nq(m)+V_m(d,t)|\le12505714,\qquad
|2(c(n,0)+c(n,1))-n+4V_0(d,t)|\le50054614.
$$
In particular the unbounded potential no longer occurs in the test itself. The west bit in the local encoding was shifted by one column. Reassigning it in the sum costs at most $5293$ by the absolute translated-kernel estimate. This works for every solution, including solutions with no supplied firing history.

## A row estimate

[RowMode.lean](RowMode.lean) and [RowsBound.lean](RowsBound.lean) give an independent quantitative refinement of the angular estimate for arbitrary labels. On the row of height $y\ge1$ set $A(t)=t/(\pi(t^2+y^2))$ and $B(t)=y/(\pi(t^2+y^2))$. Replace the two angular components by $A(t)-A(t+1)$ and $B(t)-B(t+1)$ with $t=|x-m|$, reversing the second sign on the left. On any finite positive-height set the absolute replacement cost is at most $5196$ in total. On a centered interval of any radius the **signed** row sum of the replacement is at most $2/(\pi y)$ in absolute value. The left half excludes the central point. The proof reflects and pairs both halves before using the variation of $A$ and monotonicity of $B$.

## Reproduction

In the environment of [Direction.md](Direction.md), use a fresh directory for `LandingGeometry.lean`. The shorter assembly here contains precisely the span and height inputs of [PR 399846](https://github.com/lefttosolve2/open-math-agents/pull/399846) attributed to @kamn and @joaotiagojose in the source. It omits the extra reduction declarations in the separate Triangle assembly.
```sh
python3 geometry.py Envelope.lean
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for m in LandingGeometry Cone LinearGrid CapTable FiniteGrid RealLift FieldMode RowMode RowsBound
do lean -j1 -o "$m.olean" "$m.lean"
done'
```
[Fields.txt](Fields.txt) records the new modules with checks on freshly built dependencies. The probability identity is due to [@kamn](https://github.com/lefttosolve2/open-math-agents/pull/188176). See [A402155](https://oeis.org/A402155) for the original model.
