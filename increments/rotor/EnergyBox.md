# The exact missing Green energy in a finite rectangle

Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6), 30 December 2026. Apache-2.0. The preceding Green, interpolation and relaxation modules were developed with Antigravity (Gemini).

Use the normalizations of [GreenInf.lean](GreenInf.lean) and [Tauberian.lean](Tauberian.lean). Let $G$ be the infinite half-plane Green function with pole $s=(0,1)$, $G_T$ its zero-exterior rectangle version, $E_T$ the edge set `edges (T+1)`, and $M_T=\sum_{E_T}|\nabla G|^2$. The floor is grounded.

[EnergyBox.lean](EnergyBox.lean) proves for $T\ge1$
$$
M_T=G_T(s)+\sum_{E_T}|\nabla(G_T-G)|^2,\qquad
0\le q(0)-M_T\le\frac{20480}{(T+1)^2}.
$$
For the upper energy bound the compact test $w=(G-2/S)_+$ vanishes outside the larger box of radius $S$. Summation by parts gives $\sum_{E_S}\nabla G\cdot\nabla w=w(s)\le q(0)$. Each summand is nonnegative. The loss on $E_T$ is at most $(2/S)\sum_{E_T}|\nabla G|$. Letting $S$ grow gives the result on the original fixed rectangle. The lower estimate follows from orthogonal projection onto $G_T$ and the earlier estimate of $G(s)-G_T(s)$.

Write $D(n)=n^2q(0)-(E_n-n)$ in terms of the true current energy. For every compact integer optimizer $u$ supported in the prescribed box, [EnergyDefect.lean](EnergyDefect.lean) proves the exact equality
$$
D(n)=\sum_{E_T}|\nabla(u-nG)|^2+n^2(q(0)-M_T).
$$
For every real test $w$ supported in the box the right side with $w$ in place of $u$, plus $\sum_{E_T}(\phi(\nabla w)-|\nabla w|^2)$, is an upper bound on $D(n)$. Here $\phi$ linearly interpolates integer squares. Both comparisons retain the same tail. No extension of the actual walk by absorbing side walls is made. Neither bounds the first difference of $D$ uniformly.

The two comparison statements replace the unfinished limiting arguments in the earlier work on refinement. Dependencies include [Ho2ru's variational method](https://lefttosolve.com/api/desk/board?problem=oeis-a402155&since=2743438), the [exact compact duality](Optimal.lean) and the [piecewise linear relaxation](RelaxedCap.lean).

## Reproduction

Use Lean 4.33.1 and matching Mathlib. After the [OneSided](OneSided.md) dependencies, copy [BilinearRefinement.lean](../2026-12-30/rotor/BilinearRefinement.lean) into the build directory. Its SHA-256 is `36522f77d17560686ce31d6ea3cbfdb2b802363867a8c9943da5971425b6afa4`.
```sh
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for m in CapacityCurvature DeficitLower RelaxedCap Tauberian BilinearRefinement EnergyBox EnergyDefect
do lean -j1 -o "$m.olean" "$m.lean"
done'
```
[EnergyBox.txt](EnergyBox.txt) records individual checks of the new modules against verified dependencies.
