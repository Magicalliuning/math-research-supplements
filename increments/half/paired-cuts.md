# A crossing-edge cost for weak induced blocks

Liuning Peng (Magicalliuning), with OpenAI Codex assistance. 30 December 2026.

For [Philip Weiss's question](https://mathoverflow.net/questions/516850), let a half-connected simple graph G of order at least four be partitioned into k ≥ 2 nonempty blocks. Let t be the number of individual edges between blocks and pᵢ the all-terminal reliability of the graph induced on block i, with retention probability one half. Singleton blocks have pᵢ = 1.

## Results

1. [WeakCells.lean](WeakCells.lean) proves **t ≥ 2(k−1) + the number of blocks with pᵢ ≤ 1/2**.
2. [PairedCells.lean](PairedCells.lean) allows a more flexible charge. For any chosen set S of blocks and any permutation σ preserving S with pᵢ + p_{σ(i)} ≤ 1 on S, we have t ≥ 2(k−1) + |S|. In particular, if t < 2k then every two distinct blocks have reliabilities summing to strictly more than one. If t = 2(k−1), the **product** of all block reliabilities is strictly above one half.
3. [SmallBoundary.lean](SmallBoundary.lean) specializes to ordinary cuts, using the same cut definition and induced counts as in [GeneralStructure.lean](GeneralStructure.lean). For every two-edge cut the two side reliabilities have product strictly above one half. For every three-edge cut their sum is strictly above one. Both are also checked as integer inequalities.

## Proof

Take H to contain precisely the internal edges of the partition. By [CellProbability.lean](CellProbability.lean), the internal states of different blocks are independent, and the probability that each is connected equals its own induced reliability. Every spanning state of H has at least k components, with at least one additional component for each failed block. This deterministic inequality also proves that a connected spanning state needs at least k−1 edges across the blocks, plus one for every failed block.

The [strict reflected component-count test](rank-tail.md) for H now gives a pair of nonnegative integers a,b with

    a+b = t−2(k−1),      Pr(X ≤ a) + Pr(X ≤ b) > 1,

where X counts failures in S. See [BlockDefect.lean](BlockDefect.lean). If the permutation condition holds, compare failures in S with successes after reordering by σ. For each paired index the failure probability is at least its partner's success probability. Independence permits induction over the set, giving a sum at most one for a+b < |S|. The product statement follows when a=b=0 and S contains all blocks.

This is a uniform replacement for the three-edge-cut argument in an earlier draft of the author with Antigravity/Gemini assistance. The two-edge-cut result strengthens the earlier [separate bounds](general-structure.md). The unrestricted unbounded-order question remains open.

## Verification

[Author check](paired-cuts-check.txt) and [replay script](paired-cuts-replay.sh). From a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) using Lean 4.33.1 run `lake env bash /path/to/increments/half/paired-cuts-replay.sh`. [OriginalHalf.lean](OriginalHalf.lean) checks the definitions of the [OMA statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/half-connected-spanning-subgraphs.lean) by @cenyejinxi.
