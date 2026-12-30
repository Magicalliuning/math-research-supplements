# An exact triangular integer linear test for the full landing profile

Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6), 30 December 2026. Apache-2.0.

For the [all-south process](https://oeis.org/A402155) start with the local variables and equation in [ConeGrid.md](ConeGrid.md). This step removes both the unspecified finite support and the stack bound. With $r=\lfloor\sqrt{24n}\rfloor$ put
$$C_n=\{(x,y)\in\mathbb Z^2:1\le y,\ -r\le x,\ x+y-1\le r\}.$$
Every compact signed balanced stack table $z$ at input $n$ satisfies
$$0\le z(p)\le z(0,1)\le4c(n,0)\le4n,\qquad z(p)\ne0\Longrightarrow p\in C_n.$$

In [CapTable.lean](CapTable.lean) a strict maximum above the source value would have an equal predecessor. Its direction is fixed by the maximum modulo four, contradicting extremality among maximizers. For the support claim, the two projected endpoints $x$ and $x+y-1$ of each positive site are actual landings by the signed footprint theorem. Apply the landing estimate of @joaotiagojose, as formalized in [the envelope proof](https://github.com/lefttosolve2/open-math-agents/pull/399846) using @kamn's stack lemmas. See also the [author's notes](https://oeis.org/A402155/a402155.txt).

## The remaining construction problem

Take integer fields $v,d$ supported in $C_n$ and $t$ supported in $C_n\cup(C_n-(1,0))$. Impose
$$0\le v,\quad 0\le d\le1,\quad v+d\le n,\quad 0\le t(p)\le 1+d(p)-d(p+(1,0)).$$
For each $p=(x,y)$ with $y\ge1$ require
$$4v(p)-\sum_{q\sim p}v(q)+d(p)-d(x,y+1)+t(p)-t(x-1,y)=n\mathbf1_{p=(0,1)}.$$
Only the support and its neighboring sites can contribute nontrivial equations. Each fixed input therefore uses $O(n+1)$ bounded variables and local linear constraints.

[FiniteGrid.lean](FiniteGrid.lean) proves that solutions exist for every $n$, including zero, and **every** solution has $v(m,1)+d(m,1)=c(n,m)$ simultaneously for all $m\in\mathbb Z$. The whole profile is the unique bottom projection. No legality test on a firing sequence is needed. In particular the uniform two-site bound is equivalent to finding just one feasible triple for every $n$ with
$$|2(v(0,1)+d(0,1)+v(1,1)+d(1,1))-n|\le K$$
for a single $K$. This last construction remains open.

[GridReduction.lean.in](GridReduction.lean.in) gives the implication to the exact [R2.H3 digit-table target](https://lefttosolve.com/p/oeis-a402155.R1.H4.R2.H3). [GridEnd.lean.in](GridEnd.lean.in) proves the entire first child, matching every accepted digit array to every feasible triple. The second child asks for the construction above. No fixed-target boundedness claim follows without it.

## Reproduction

From this directory with Lean 4.33.1 and matching Mathlib, run the prerequisite builders as described in [README.md](README.md) through WorkCheck, then run
```sh
python3 build_grid.py
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for m in WorkCheck Cone LinearGrid LandingGeometry CapTable GridProof
do lean -j1 -o "$m.olean" "$m.lean"
done'
```
The assembler checks both generated hashes. In [Triangle.txt](Triangle.txt) the last module was checked with the filename FiniteGrid.lean. The script writes those same bytes as GridProof.lean to preserve the smaller source file. The checks used the already verified WorkCheck import. These are individual Lean checks, independent of any platform review.
