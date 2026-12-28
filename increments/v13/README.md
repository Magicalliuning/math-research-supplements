# Testing every weak blocker with a single finite packing

Liuning Peng · 29 December 2026 · Lean 4

For a full-dimensional convex polytope in Euclidean three-space with uniform volume density, the following test characterizes [mono-instability](https://lefttosolve.com/physics/p/fewest-vertices-homogeneous-mono-unstable-polyhedron). It uses homothetic copies of the same solid. It works for arbitrary vertex counts, including thirteen. The minimum vertex count remains open here.

## Test

Let the vertices be distinct and exhaust the extreme points of their convex hull $K$. Use any finite collection $s$ of pairs $(a,t)$ with $a\in K$ and $0<t\le 1/2$ such that the closed sets $(1-t)a+tK$ are pairwise disjoint.

For a proposed parent $y$ of a vertex $x$, set $u=y-x$. Choose a vertex $z$ minimizing $u\cdot z$ and put $f(w)=u\cdot(w-z)$. Keep the arrow if

$$
\sum_{(a,t)\in s} t^3\big((1-t) f(a)+t f(x)\big)\le f(x).
$$

Ties of minimizing vertices give the same test. Ignore self-arrows when counting parents.

* [exactGraph](Simultaneous.lean) proves that **one finite packing** recovers the entire true weak blocking graph. Every packing keeps every true arrow, including zero directional derivatives.
* [criterion and reduction](Main.lean) prove that a solid has exactly one strict boundary maximum of distance to its volume centroid if and only if **every packing** leaves at most one vertex without a parent. Parent choices may depend on the packing.
* [fixedMap](Main.lean) covers any fixed parent map and root, including all path placements and branching trees. Every off-root parent must be distinct from its child.

A single packing with two parentless vertices therefore rules out a proposed solid. No upper bound on the packing size or finite universal list of packings is proved. There is no exclusion of a whole thirteen-vertex tree type in this result.

## Why this works

Write $G$ for the volume centroid. The arrow is genuine precisely when $f(G)\le f(x)$. On a copy of scale $t$, the integral of $f$ divided by the volume of $K$ is $t^3((1-t)f(a)+tf(G))$. For $f(G)\le M=f(x)$, add the constant $M-f(G)$ to $f$ and integrate the resulting nonnegative function over disjoint copies. This proves the displayed inequality.

If $f(G)>M$, subtract $d=(f(G)-M)/2$ instead. The shifted function has mean $M+d$, and its integral on each copy divided by the original volume is bounded above by the corresponding summand since $t\le1/2$. [Vitali covering](Cover.lean) supplies a countable disjoint family covering almost all of $K$, including the case of centers on the boundary. A sufficiently large finite subfamily violates the inequality. The same family works for all finitely many false arrows by convergence of the integrals. [Blocking.lean](Blocking.lean) proves that a genuine step to a different parent strictly increases squared radius. A farthest vertex must therefore be the unique exception when only one is allowed.

## A single test for every count up to thirteen

[Cuts.lean](Cuts.lean) removes the need to prescribe the extreme points or even require distinct labels. Give any list of 13 points whose convex hull has nonempty interior. Retain arrows as above, including arrows between coincident positions. Call a nonempty subset of labels closed if no retained arrow leaves it.

**V13.excludeThrough13.** No solid with at most 13 vertices is mono-unstable if and only if for every such list there exists a finite packing, with all ratios at most one half, leaving two disjoint closed subsets. The same equivalence works with any label count in V13.atMost.

For the forward implication, choose the packing that recovers the true graph. Each strict maximum gives a closed subset consisting of all its labels. For the reverse implication, a farthest label in any closed subset must be a strict maximum, since movement to a different blocking position increases the squared radius. The subset also contains every other label at that position. Thus two disjoint closed subsets give two distinct maxima, even when the list has repetitions. An arbitrary shorter list of extreme points can be padded by repeating labels. Conversely the extreme points of any generating list give the same convex hull and their number cannot exceed the list length.

This reduces the lower-bound problem without relying on the proposed twelve-vertex exclusions. It does not exhibit the required packings for all lists.

## Reproduction and attribution

Use Lean 4.33.1 with Mathlib revision recorded in [lakefile.toml](lakefile.toml). From this directory with elan installed, run

~~~sh
lake update
lake exe cache get
lake env bash check.sh
~~~

The author-side check used the pinned prebuilt Mathlib dependency and compiled all nine local modules in order into an empty output directory. [Audit.lean](Audit.lean) checks the specialization at 13 and prints definitions, types and transitive axioms. [Build output](verification.txt) records only propext, Classical.choice and Quot.sound for the audited results. No independent review is claimed.

This AI-assisted research and formalization used OpenAI Codex. [Boundary.lean](Boundary.lean) adapts contact lemmas from Peng's [earlier pyramid work](https://hexagonmath.org/abs/2612.02302). See also [Bozóki, Domokos, Papp and Regős](https://arxiv.org/abs/2401.17906v2) on the blocking method, [the earlier tree filter](../../thirteen-vertices) and 0thomas's proposed bounds [351492](https://github.com/lefttosolve2/open-math-agents/pull/351492) and [375363](https://github.com/lefttosolve2/open-math-agents/pull/375363). None of those tree exclusions is an input to the Lean result. No priority claim is made.
