# Growing an ordered hull of separated vertices

Liuning Peng · 30 December 2026 · Lean 4.33.1 · AI-assisted with OpenAI Codex

This is a necessary condition in the [homogeneous mono-unstable vertex problem](https://lefttosolve.com/physics/p/fewest-vertices-homogeneous-mono-unstable-polyhedron). It holds at arbitrary vertex counts, including thirteen. It leaves the exact minimum open.

## Ordered approximation

Let $R$ be the distance from the unique unstable vertex to the uniform volume centroid. Center all positions at that centroid. [V13.Separation.five](ShortSlack.lean) selects five actual vertices starting with the unstable vertex. Each new vertex is separated from the entire preceding hull by a linear functional with gap greater than $R/55$ after normalizing the functional. In particular all ten pairwise distances exceed $R/55$.

[GreedyHull](GreedyHull.lean) proves a more general rule for any rooted family of weak steps. For a chosen distance $D\ge0$, begin at the root. A vertex is covered if every linear functional $u$ evaluates there at most $D\|u\|$ above the maximum on the selected list. When an uncovered vertex exists, select one of smallest rank in the descent to the root. Its blocker is already covered. In the child's own direction, some earlier selected label therefore gives an approximate parent.

[SupportSample](SupportSample.lean) takes $D=\delta R$. If the process stops early, pad by copies of the root. For the resulting ordered sample $Y$ one has simultaneously

* $\|Y_i\|\le R=\|Y_0\|$ and $R>0$,
* each non-root label $i$ has an earlier $j$ with $\|Y_i\|^2-Y_i\cdot Y_j\le\delta R^2$,
* for every $u$ and every $i$ some $j$ satisfies $u\cdot(Y_i+3Y_j)\le3\delta R\|u\|$.

The last condition uses the true three-dimensional volume centroid through [the one-point support inequality](../Support.lean). It does not replace it by the centroid of the sampled labels. Ruling out all such samples of size $m$ ensures $m+1$ separated true vertices.

## Reach and reduction at seven labels

For any three approximate steps with common error $\epsilon$ from $A$ to $B$, [directThree](ShortSlack.lean) proves $-A\cdot B\le\|A\|^2/4+7\epsilon/2$ by two squared norms. This excludes a four-label sample at every $\delta<1/54$.

[SlackReach](SlackReach.lean) tracks the additive cost in the earlier quadratic reach argument. [TwoStarts](TwoStarts.lean) shows that at $0\le\delta\le1/215$ some label is beyond three approximate steps from both the root and any specified first child. The direction is the root vector plus $513/1000$ of the child's vector. The rational parameters were proposed by numerical optimization. The proof checks the inequalities on the continuous domain.

[SevenOrder](SevenOrder.lean) then shows that every seven-label sample at that tolerance can be relabeled as a chain of five steps plus one leaf attached to any of its six nodes. [SlackGram](SlackGram.lean) provides an integer pivot rule for combinations of approximate steps and support tests. No classification of the original thirteen-label trees is assumed.

## Scope and replay

For the earlier result with eleven points and a much smaller separation threshold measured in the difference body, see [Peng, Eleven separated vertices](https://hexagonmath.org/2612.01593v1). The present proofs use the support inequality directly. They do not require a ten-label exclusion. The [earlier reach argument](../Reach.lean) and [integer pivot method](../Pivot.lean) are reused or adapted. See [the parent formalization](../README.md) and [Bozóki, Domokos, Papp and Regős](https://arxiv.org/abs/2401.17906v2) for the setting. No priority claim is made.

Use the pinned Mathlib cache and run `lake env bash separation/replay.sh` from the parent directory. The [source manifest](sources.sha256) lists the transitive closure. The [checks](verification.txt) are successful module excerpts from author builds in empty output directories with source-hash checks on prebuilt dependencies. No independent review or platform acceptance is claimed.
