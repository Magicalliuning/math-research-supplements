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

## A closed cover

[ShortProof](ShortProof.lean) states the necessary data as a `State`. The mark has coordinates $(x,y)/32768$ relative to equal-length orthogonal axes, the first of which is the root. There are four requirements.

* The chart of the original solid contains $(1,0)$.
* Every tested point in the triangle with vertices zero, the root and the mark is available.
* The mark satisfies the support bounds for two steps from the root.
* Every plane valid for two steps from the root and three from the mark holds on the solid. If its affine function is $a+bx+cy$ in normalized coordinates, the linear part is at most $3a$ at the root and the mark.

[ShortCheck](ShortCheck.lean) verifies the integer bounds on all the relevant corners. [ShortCover](ShortCover.lean) proves `allClosed`, ruling out a State on the entire rectangle $[-1,1]\times[0,1]$ in normalized coordinates. The proof splits into 57 closed rectangles. In 27 the mark cannot be reached, 13 violate one-third support, and 17 are ruled out by the integral tests above. Every cut retains its common boundary. The proof covers each rectangle continuously.

## Exclusion on the full solid

[ShortBridge.escape](ShortBridge.lean) discharges the four requirements. Let $K$ be a full-dimensional compact convex solid in three-space, $G$ its volume centroid, $L$ any linear map, and $X$ a finite family with convex hull $L(K-G)$ and the one-third support property. Choose a nonzero root $R$ in $X$. For **every** label $B$ reachable within two weak steps from $R$, some label is outside both the two-step region of $R$ and the three-step region of $B$. The paths may use intermediate points anywhere in the observed convex hull, and repeated positions are allowed. Thus even this enlarged pair of regions cannot cover $X$. The one-third property follows for a linear image of the centered generating list by [SupportSample](../separation/SupportSample.lean) and [CornerSpread](../separation/CornerSpread.lean).

If such a cover existed, support in the root direction would force the mark to have nonzero transverse coordinate. [ShortFrame](ShortFrame.lean) puts that coordinate on the positive side and supplies an equal-length orthogonal frame in the normalized domain. Both starting points have preimages in the original body. Convexity gives the triangle, the weak walks give the plane inequalities, and one-third support supplies both upper bounds. The chart is pulled back through $L$ before applying the shell integrals. In particular no planar area centroid is substituted in a singular image.

## Eight true corners

[ShortPath](ShortPath.lean) proves that a nonzero passing observation of a normalized list with at most eight true corners must have exactly eight. Its recovered weak path on the corners can be rooted **only at an endpoint or its immediate neighbor**, up to reflection. This does not limit the number of additional vertices hidden by a projection. The two remaining arm-length pairs are $(7,0)$ and $(6,1)$.

Indeed, [the diameter restriction](../separation/PathTight.lean) forces two root paths with seven edges in total. [The four-step obstruction](../separation/ObservedEscape.lean) rules out $(4,3)$. For $(5,2)$ take the depth-two point on the longer side. Every label within depth two is reached from the root in two steps, and each deeper one is reached from that mark within three steps. This contradicts the new exclusion. For arbitrary weak trees, `necessary` requires that each depth-at-most-two label miss a label of depth at least three as a descendant within three steps.

## Application to thirteen labels

[ShortVolume](ShortVolume.lean) returns to the [compact volume criterion](../extreme/VolumeGoal.lean). On the zero set of the three unnormalized first moments, any controls producing a covered pair have zero volume. This test permits intermediate points in the full hull even when no corresponding parent edge is chosen in the generation. The theorem `remaining13` gives an equivalence for $V_U=14$ with just the uncovered controls left to consider. It does not assert that they have zero volume.

## Verification

Use the parent's pinned Mathlib revision and run `lake env bash shortfan/replay.sh` from the parent directory. The [manifest](sources.sha256) includes the transitive dependencies. [Author checks](verification.txt) record successful modules from fresh output directories using hash-checked earlier dependencies. Some successful modules were built alongside unrelated attempts and then imported in a separate audit. No independent acceptance or priority claim is made. For context see [the previous diameter restriction](../separation/PathTight.lean), [Bozóki et al.](https://arxiv.org/abs/2401.17906v2) and [the earlier computational lower-bound submission](https://github.com/lefttosolve2/open-math-agents/pull/375363).
