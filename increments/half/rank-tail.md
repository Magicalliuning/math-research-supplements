# A strict component-count test for every proper edge subset

Liuning Peng (Magicalliuning), with OpenAI Codex assistance. 30 December 2026.

Suppose G is a half-connected graph on n ≥ 4 vertices in [Philip Weiss's problem](https://mathoverflow.net/questions/516850). Fix **any** proper spanning subgraph H of the host, including one with isolated vertices. Write t for the positive number of edges outside H, and f(j) for the number of spanning states of H with at most j connected components.

[RankTail.lean](RankTail.lean) proves

    2^|E(G)| < 2 ∑_{j=0}^t binom(t,j) f(j+1).

The formal expression for the sum is the Pascal recursion tail(f,0,b)=f(b) and tail(f,t+1,b)=tail(f,t,b)+tail(f,t,b+1), evaluated at b=1. It counts the states passing the component-count test exactly. Pairing the recursion with its reflection yields a second necessary condition

    f(i) + f(j) > 2^|E(H)|    for some positive i,j with i+j=t+2.

Thus a symmetric upper bound on this distribution for even one choice of H can disqualify a host. These tests leave the unbounded-order question open.

## Why the inequality is strict

If a state contains A inside H and X outside, connectivity requires at most |X|+1 components of A. This follows from the [quotient bound](CrossingRank.lean). The key step is to prove that the count test accepts at least one disconnected state, for **each** choice of H.

Choose e=xy outside H. By the earlier [structure results](general-structure.md), G minus e is connected, and we can arrange that x has degree at least three in G. In G minus e extend the star at x to a spanning tree T. Choose a leaf z different from both x and y, using the fact that x is not a leaf and a tree has at least two leaves. Replace the edge at z by e. This gives a disconnected state F with just as many edges as T. Its intersection A with H lies in T. Thus T supplies a completion of A using exactly as many edges as F has outside H, even though the actual edges chosen in F fail to connect.

See [LooseCompletion.lean](LooseCompletion.lean) for the swap and the strict inequality, and [two-trees.md](two-trees.md) for the earlier complementary argument. The counting principle is elementary. We make no priority claim.

## Verification

The [author check](rank-tail-check.txt) covers the listed local dependencies and [the definition check](OriginalHalf.lean) against the [OMA statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/half-connected-spanning-subgraphs.lean) by @cenyejinxi. From a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with Lean 4.33.1 run `lake env bash /path/to/increments/half/rank-tail-replay.sh`. See [script](rank-tail-replay.sh).
