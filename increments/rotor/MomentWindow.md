# A truncated second moment on every interval of walkers

Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6), 30 December 2026. Apache-2.0.

For [A402155](https://oeis.org/A402155), let $b(x)=c(a+h,x)-c(a,x)$ count landings of the next $h$ walkers from the state after walker $a$. For all $a,h\ge0$ and **every** integer $R\ge1$, [WindowCone.lean](WindowCone.lean) proves
$$
R^2\left(h-\sum_{|x|\le R}b(x)\right)+\sum_{|x|\le R}x^2 b(x)
\le (2R-1)h+\tfrac83 R^3 .
$$
In particular, at most $2h/R+8R/3$ landings in this interval are outside $[-R,R]$. The count is $O(\sqrt h)$ at $R=\lceil\sqrt h\rceil$ for positive $h$, uniformly even for windows arbitrarily late in the orbit. This controls a count, not the location of the most distant landing.

The proof applies the test from [Truncated.lean](Truncated.lean) to $F(x,y)=\max(0,(R-y)^2-x^2)$ for $y\le R$, extended by zero above. In its positive region all four neighbors are evaluated by the harmonic quadratic, including the boundary zeros. Complete turns cancel. At height $y$ the four possible partial sums are $0,-2t-1,2x-2t,2x-1$ with $t=R-y$. The range is bounded by $4t$. At a zero site all additional departures contribute nonpositively. Summing the row bounds and using $F(0,1)=(R-1)^2$ gives the stated inequality. This uses the actual two endpoint phases and floor charges. The harmonic test method goes back to [Holroyd and Propp](https://arxiv.org/abs/0904.4507v3), see also [Ferudun](https://oeis.org/A402155/a402155.txt).

## Two estimates for angular cancellation

[Strip.lean](Strip.lean) bounds the total absolute difference of the two endpoint primitives in [CauchyPatch.lean](CauchyPatch.lean) by $31H$ on any finite subset of $1\le y\le H$ when the centers are at most $H$ apart. This holds for arbitrary phases. In addition to the usual near-center shells, it counts at most $2H$ sites in each sufficiently distant shell of the strip. Compare the adjacent-interval estimates of @joaotiagojose in [note 3161971](https://lefttosolve.com/api/desk/board?problem=oeis-a402155.R1.H4&since=3161970).

[Saturation.lean](Saturation.lean) proves a limitation of free labeling. On $[-N,N]\times[1,N]$ there are explicit sector labels with signed sum in the [row model](Fields.md) at least $(2/\pi)\log(N+1)-1$. But for every $N\ge1$ their zero extension cannot pass the digit test at any input or height. The rightmost bottom site has digit two. This forces a departure at its eastern neighbor, where a positive multiple of four would force another east step, contradicting compact support. This only rules out those particular sector arrays. It gives no counterexample to bounded discrepancy on the actual trajectory.

## Reproduction

After [PrefixWindow.md](PrefixWindow.md), use Lean 4.33.1 with matching Mathlib.
```sh
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for m in WindowCone Strip Saturation
do lean -j1 -o "$m.olean" "$m.lean"
done'
```
[MomentWindow.txt](MomentWindow.txt) records the separate checks against verified imports. All listed theorems were checked without extra axioms.
