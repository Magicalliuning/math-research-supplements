# A three-quarters density restriction in every binary subspace

Liuning Peng (Magicalliuning), with OpenAI Codex assistance. 30 December 2026.

Let G have order at least two and connected spanning count prime to three. This includes all [half graphs](https://mathoverflow.net/questions/516850). At each vertex select its singleton, open neighborhood or closed neighborhood. Write T for the collection of **distinct** selected sets. For any finite family M closed under symmetric difference, including equal inputs, [TransverseDensity.lean](TransverseDensity.lean) proves

    4 |T ∩ M| ≤ 3 |M|.

The same bound applies to the open neighborhoods alone. In the independent-set reduction it applies to the union of all added neighborhoods and all old singletons, in the binary space on the old vertices. Repeated copies are counted only once.

Apply the [two-bit labeling criterion](transverse-tests.md) to the selection. Each selected set has a nonzero sum. Translation by a member of a fiber of the sum map injects that fiber into the zero fiber, so the zero fiber covers at least a quarter of M. This is a direct finite-set consequence of the labeling criterion. In the terminology of binary matroids, it uses a subspace of codimension at most two disjoint from the tested points. See [Tidor, 2015, revised 2017](https://arxiv.org/abs/1508.07278) for critical-number context. No claim is made that the density condition alone suffices for half connectivity.

[Author verification](transverse-density-check.txt) and [full build order](transverse-density-replay.sh). Run `lake env bash /path/to/increments/half/transverse-density-replay.sh` from a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with Lean 4.33.1. [OriginalHalf.lean](OriginalHalf.lean) checks definitions against the [OMA statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/half-connected-spanning-subgraphs.lean) by @cenyejinxi.
