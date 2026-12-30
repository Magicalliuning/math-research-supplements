# Two groups of short weak walks

Liuning Peng · 30 December 2026 · Lean 4.33.1 · AI-assisted with OpenAI Codex

This directory develops a test for projections of a **three-dimensional uniform solid** in the [mono-unstable vertex problem](https://lefttosolve.com/physics/p/fewest-vertices-homogeneous-mono-unstable-polyhedron). All integral tests are imposed on the original volume measure. They allow a rank-deficient observation. The minimum vertex count is open.

## Continuous bounds from corners

Let a step from $A$ to $B$ mean $B\cdot B\le A\cdot B$. In [CapBalls](CapBalls.lean) an endpoint of two steps satisfies

$$
\|(4p^2-q^2)q B - p^2 q A\| \le 2p^3\|A\|
$$

for every positive $p,q$ with $4p^2>q^2$. For three steps the corresponding triple of coefficients is $((8p^2-4q^2)q^2,p^2 q^2,p^2(4p^2-q^2))$ with $4p^2>2q^2$.

By the [weak-step parametrization](../extreme/BallSteps.lean) a fixed walk can be realized by a product of linear maps that gives admissible steps from **every** starting vector. Hence a linear support bound for all endpoints starting at each corner of a rectangle extends throughout that closed rectangle. The four proofs may use different enclosing balls. See [ShortAxes](ShortAxes.lean) and [ShortRect](ShortRect.lean).

## Integral tests

The 17 files from [ShortPacket0](ShortPacket0.lean) to [ShortPacket16](ShortPacket16.lean) are conditional contradictions. Each uses a list of supporting planes and two specified points in a centered chart of a full-dimensional body. A polynomial nonnegative on that body has nonnegative integral over the shell left after removing a homothetic copy of ratio $9999/10000$ based at a marked point. Combining two such inequalities and integrating the exact polynomial identity gives a contradiction to zero first moments. The kernel checks all coefficients by [bivariate interpolation](../GridSix.lean) and [the volume argument](../ShellIntegral.lean). [PacketAudit](PacketAudit.lean) imports all 17 and reports the axioms again. Clarabel proposed the multipliers.

The packet checks alone do not show that the planes or the two points are available. This distinction matters when the intermediate mark varies.

## Verification

Use the parent's pinned Mathlib revision and run `lake env bash shortfan/replay.sh` from the parent directory. The [manifest](sources.sha256) includes the transitive dependencies. [Author checks](verification.txt) record successful modules from fresh output directories using hash-checked earlier dependencies. Some successful modules were built alongside unrelated attempts and then imported in a separate audit. No independent acceptance or priority claim is made. For context see [the previous diameter restriction](../separation/PathTight.lean), [Bozóki et al.](https://arxiv.org/abs/2401.17906v2) and [the earlier computational lower-bound submission](https://github.com/lefttosolve2/open-math-agents/pull/375363).
