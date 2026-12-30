# Cubic errors for the real bilinear refinement

Liuning Peng (@Magicalliuning) with Antigravity (Gemini) and OpenAI Codex (GPT-6). 30 December 2026. Apache-2.0.

These are local estimates for [OEIS A402155](https://oeis.org/A402155), working toward a comparison between inputs $n$ and $m^2 n$. They do not give bounded discrepancy.

[RefinedGradient.lean](RefinedGradient.lean) defines $I_m f$ by multiplying coarse values by $m$ and interpolating bilinearly at mesh $1/m$. For every $m\ge1$ and fine site $(X,Y)$ with $Y\ge0$, put $x=\lfloor X/m\rfloor$, $y=\lfloor Y/m\rfloor$, $r=\max(|x|,y)$. When $r\ge4$, the infinite half-plane Green function satisfies
$$
|m^2G(X,Y)-I_mG(X,Y)|\le10^6 m/r^3.
$$
For **each** unit vertical and horizontal difference the corresponding error is at most $2\cdot10^6/r^3$, with no factor of $m$. The proof also bounds changes of the parallel gradients across a coarse cell by $2\cdot10^6/r^3$. The finite differences include the last subcell adjoining the next mesh line. The real-valued estimates use the pointwise [dipole bounds](Dipole.md) and [unit-square estimates](Gradient.md).

[EdgeCut.lean](EdgeCut.lean) gives a Lipschitz cutoff and two edge inequalities. The outer inequality combines the piecewise linear interpolation penalty with the squared gradient error. Convexity of the linear interpolation of integer squares cancels the quadratic Jensen gap, leaving an error depending on the change of the harmonic gradient rather than on the potentially much larger integer gradients. The inner inequality uses the universal $1/4$ penalty. These are ingredients of a global comparison, whose summation does not follow from the individual estimates alone.

Reproduce after [EnergyBox.md](EnergyBox.md) with Lean 4.33.1 and matching Mathlib.
```sh
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for m in RefinedGradient EdgeCut
do lean -j1 -o "$m.olean" "$m.lean"
done'
```
[Refinement.txt](Refinement.txt) reports the checks. EdgeCut has one unused hypothesis warning in an interval reindexing lemma. The published arguments repair the local estimates in the previous draft. In particular the affine weights in the gradient comparison must be used with the correct sign.
