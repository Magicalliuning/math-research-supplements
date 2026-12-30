# The old vertex count in the integer reduction must exceed the number of columns by an unbounded amount

Liuning Peng (Magicalliuning), with OpenAI Codex assistance. 30 December 2026.

Consider a **single** solution of the integer equation in [R2.H2](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/half-connected-spanning-subgraphs.R2.lean) for [Weiss's problem](https://mathoverflow.net/questions/516850). Let k be the total multiplicity of neighborhoods, each of size greater than k, and let n be the number of old vertices. In particular n is the size of the underlying array, not the order n+k of the realized graph. Define

    B(t) = (2t+2) 2^t,        K(t) = 12 (t+1) (B(t)+12).

[FanExcess.lean](FanExcess.lean) proves **k ≥ K(t) implies n > k+t+1** for every nonnegative t. No choice of old edges or arrangement of the neighborhoods escapes the bound. In particular there can be no sequence of individual solutions with unbounded k and bounded n−k. This leaves the unrestricted existence assertion in R2.H2 open.

## A general probability estimate

In an arbitrary half graph designate s vertices as exceptions, leaving at least two ordinary vertices. In a random spanning state, the probability that some two ordinary vertices are disconnected is at least 2^(-B(s)). Paths may use the exceptional vertices. See [ReserveEdges.lean](ReserveEdges.lean) and [ReserveGap.lean](ReserveGap.lean).

Start with no exceptions marked and let m count all edges touching a marked vertex. Mark another exceptional vertex when its degree is at most m+2s+2. Each step at most doubles m+2s+2. Grant free connections on all unmarked vertices. Since that class contains two ordinary vertices, the [strict repair gap](FailedCut.lean) gives a reliability at least 1/2+2^(−m−1). Each remaining unmarked exception has more than m+s+2 ordinary neighbors. A union bound puts the probability that any of them misses all such edges at most 2^(−m−2). The remaining gap forces disconnection among ordinary vertices with the claimed probability.

## Applying it to the arrays

Realize each occurrence of a neighborhood as one separate independent vertex, using [the signed count formula](arrays.md). Suppose n ≤ k+t+1. Each column misses at most t old vertices. Double counting gives at most t old vertices that lie in fewer than k/(t+1) columns. Mark these as the exceptions in the preceding estimate. Every pair of columns shares at least k+1−t old neighbors.

Put h = floor(k/(12(t+1))). At the stated threshold h ≥ B(t)+12. By [FanLoad.lean](FanLoad.lean) and [FanCoverage.lean](FanCoverage.lean), every new vertex can reach a designated new root except with probability at most 2^(−3h), using separate two-edge paths. Every ordinary old vertex touches a new vertex except with probability at most 2^(−3h). The union bound over all n+k vertices gives a failure probability at most 2^(−h), a contradiction.

## Verification and references

[Author check](array-excess-check.txt) and [replay script](array-excess-replay.sh). From a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) using Lean 4.33.1 run `lake env bash /path/to/increments/half/array-excess-replay.sh`. [OriginalHalf.lean](OriginalHalf.lean) checks the original definitions against [the OMA statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/half-connected-spanning-subgraphs.lean) credited to @cenyejinxi. The array test, multiplicity and edge-count definitions are in [IntegerArray.lean](IntegerArray.lean) and [NeighborhoodBag.lean](NeighborhoodBag.lean). The parent reduction was [merged in PR 401031](https://github.com/lefttosolve2/open-math-agents/pull/401031).
