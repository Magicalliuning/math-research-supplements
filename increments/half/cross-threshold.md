# An exponential side-size condition for every complete bipartite span

Liuning Peng (Magicalliuning), with OpenAI Codex assistance.

Suppose an exact half graph can be partitioned into parts of sizes r and t with 4 ≤ r ≤ t and every cross edge present. **Edges within both parts are arbitrary.** Then

    2 (2^r−1)^t < (2^r)^t,
    t > (2^r−1) log 2.

Here log denotes the natural logarithm. [CrossThreshold.lean](CrossThreshold.lean) proves the exact integer restriction and the real consequence. In particular the first is equivalent to saying that the larger side of the bare complete bipartite subgraph has probability below half of having every vertex non-isolated. The statement is about a host of order r+t with any extra same-side edges.

## Proof

Write u=1−2^(−r). The bare bipartite graph has reliability at least u^t−r(3/4)^t. If u^t ≥ 1/2 then for r ≥ 11 the [arithmetic window bound](MixedWindows.lean) forces this lower estimate strictly above half. For r from 4 through 10 use the stronger [cut estimates](JoinCuts.lean) over certified ranges and the exact count for the four-by-four corner. Adding edges cannot lower reliability. This proves the strict restriction with no assumption of an independent side. Taking logarithms and using −log u ≤ 1/(2^r−1) gives the second inequality.

## Small outside parts

[SmallOutside.lean](SmallOutside.lean) proves that when t < r and r ≥ 4, a base of reliability at least 3/4 joined to an arbitrary outside graph has reliability above one half. The graph where the outside has no internal edges already suffices. The proof uses the induced-state projection, and the estimate r 2^(−r) ≤ 1/4. A separate finite check with the earlier clique formulas proves the analogous exclusion for a clique base starting at r=4.

Combining the latter with [the majority theorem](mixture-size.md) shows that **Kᵣ joined to any mixture of isolated vertices and independent edges is excluded for r ≥ 4, with no restriction on the size of the mixture**. The Lean predicate Rows expresses the partition into blocks. These are structural exclusions and leave [the unrestricted problem](https://mathoverflow.net/questions/516850) open. Earlier work on [join edge-connectivity bounds](join-blowup-bounds.md), clique counts and monotonicity was developed with Antigravity/Gemini assistance.

[Author check](cross-threshold-check.txt) and [replay](cross-threshold-replay.sh). From a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with Lean 4.33.1 run `lake env bash /path/to/increments/half/cross-threshold-replay.sh`. [OriginalHalf.lean](OriginalHalf.lean) checks the definitions against [the OMA statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/half-connected-spanning-subgraphs.lean) credited to @cenyejinxi.
