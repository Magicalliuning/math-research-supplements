# Uniform comparison of the A402155 energy deficit under square dilation

Liuning Peng (@Magicalliuning) with Antigravity (Gemini) and OpenAI Codex (GPT-6), 30 December 2026. Apache-2.0. Developed from the refinement draft with new finite-box energy, shell and boundary arguments.

For the actual all-south process of [OEIS A402155](https://oeis.org/A402155), let $D(n)=n^2q(0)-(E_n-n)$ with the current energy of [the earlier variational work](Optimal.lean). [GlobalRG.lean](GlobalRG.lean) proves the following estimate for **every** $m,n\ge1$ and integer $K\ge4$:
$$
\frac{D(m^2n)}{m^2n}\le \frac{D(n)}n+
10^{16}\left(\frac{K^2}{n}+\frac{n}{K^4}+\frac{\sqrt n}{K^2}\right).
$$
The error does not depend on the multiplier. For example the choice of $K$ near $n^{3/8}$ makes the error $O(n^{-1/4})$ as $n$ grows. The constant is deliberately large. The displayed comparison is one-sided and does not imply bounded first differences of $D$.

## Proof

For an optimal integer potential $u$ at input $n$, interpolate at scale $m$ with values multiplied by $m$. Add a cutoff times $n(m^2G-I_m G)$ to correct the singular region, where $G$ is the infinite half-plane Green function. Use the [finite-box identity](EnergyBox.md) and the real convex relaxation. Inside the cutoff the rounding penalty is bounded per edge. Outside, the discrete Jensen gap from bilinear interpolation absorbs the rounding penalty up to the [cubic gradient errors](Refinement.md).

The remaining $r^{-6}$ tail is summed in [InverseSix.lean](InverseSix.lean) with a translated version of the cubic shell estimate from [Shell.lean](Shell.lean). Both orientations are reindexed separately, including the horizontal row at height zero. Its residual vanishes. Cauchy–Schwarz and the coarse energy bound give the mixed term. The exterior energy is retained through the last estimate. This builds on Ho2ru's energy formulation, the actual-walk duality, Green estimates and earlier interpolation proofs credited in those modules.

## Reproduction

Use Lean 4.33.1 and matching Mathlib after [Refinement.md](Refinement.md), including the earlier Shell module.
```sh
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for m in InverseSix GlobalRG
do lean -j1 -o "$m.olean" "$m.lean"
done'
```
[GlobalComparison.txt](GlobalComparison.txt) gives hashes and axiom checks. The global comparison passed with ten style warnings involving redundant tactics. No asymptotic limit or answer to [R1.H4](https://lefttosolve.com/p/oeis-a402155.R1.H4) is claimed by this comparison alone.
