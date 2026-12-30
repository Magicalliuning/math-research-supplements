# A lower bound on internal edges and a saving for vertex covers

Liuning Peng (Magicalliuning), with OpenAI Codex assistance.

Let G be any half graph in [Weiss's problem](https://mathoverflow.net/questions/516850). Partition the graph into a side R of r ≥ 80 vertices and its complement U of size t. Write e for the number of edges internal to U.

* If r ≤ t and every cross edge is present then **2^r ≤ 256((2r+1)e+3)**. This complements the [previous edge bound](join-price.md) even for t very close to the minimum possible size.
* If R is a vertex cover, so e=0, the cross edges may be arbitrary. In this case

      t < 2^r log 2 − (2^r−768)/(256r).

  The subtractive term is positive. This improves the estimate obtained directly from the [isolation bound](log-isolation.md).
* Without either restriction, [CoverBudget.lean](CoverBudget.lean) gives

      2^r + 256rt < 256r 2^r log 2 + 768 + (1024r+256)e.

All logarithms are natural. No regularity condition is imposed inside R. These are necessary conditions for half connectivity and leave the unbounded-order problem open.

## Proof

Call a vertex in U exceptional when its entire open neighborhood differs from R. Let b be their number. If 2t ≥ 2^r then

    2^r ≤ 256(e + rb + 3).

Indeed if fewer than 2^r/4 vertices of U are nonexceptional, then b itself is large. Otherwise [the repeated-neighborhood estimate](outside-edges.md) applies. There are at most e+rb edges not internal to the combined group of R and the nonexceptional vertices. See [SetClones.lean](SetClones.lean).

When every cross edge is present, each exceptional vertex lies on an internal edge. Thus b ≤ 2e, and the [crossing threshold](cross-threshold.md) implies 2t ≥ 2^r. In general each exceptional vertex of internal degree zero contributes at least two units of size 2^(−r) to the expected number of isolated vertices. Every exceptional vertex of positive internal degree can be charged twice its internal degree instead. This gives t+b < 2^r log 2 + 4e. Combine the two restrictions on b and handle 2t < 2^r directly. See [HalfSides.lean](HalfSides.lean).

## Verification

[Author check](cover-correction-check.txt) and [replay](cover-correction-replay.sh). From a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) using Lean 4.33.1 run `lake env bash /path/to/increments/half/cover-correction-replay.sh`. Definitions are checked against the [upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/half-connected-spanning-subgraphs.lean) by @cenyejinxi.
