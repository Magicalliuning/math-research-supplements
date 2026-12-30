# Equal-degree independent sets and the edges left outside a twin class

Liuning Peng (Magicalliuning), with OpenAI Codex assistance. 30 December 2026.

These are necessary conditions for [Weiss's exact half question](https://mathoverflow.net/questions/516850). They use the [integer Padé bound](power-separation.md), based on the classical binomial approximation in [Bennett, Filaseta and Trifonov, Lemma 2.1](https://doi.org/10.4064/aa134-3-2).

## Arbitrary neighborhoods

Let G have M edges and exactly half of its spanning states connected. Choose any independent set I of k vertices, all of degree d ≥ 26. The neighborhoods may differ. Let N count disconnected spanning states in which every member of I is non-isolated. Put m = 2^(floor(d/2)+3).

[LiveGap.lean](LiveGap.lean) proves the strict integer inequality

    2^M < 4 N (2^(d+1))^(2m+2).

Thus the failure probability after subtracting off isolation of members of I has a positive lower bound depending only on d. This is the joint probability of disconnection and non-isolation on I. Independence gives non-isolation probability (1−2^(-d))^k. For k below 2^d/4 use Bernoulli's inequality. Otherwise apply the integer separation theorem at 1/2.

[LiveCut.lean](LiveCut.lean) gives a corresponding restriction on common neighbors. Suppose a nonempty vertex set V of size at most 2^d covers the graph together with I. For **every** x in V, there is a different y in V with fewer than

    3 (2 + d + m + (d+1)(2m+2))

common neighbors with x. Indeed if every y has so many common neighbors, a union bound over missing two-edge paths contradicts the lower bound on N. The intermediate vertices can be anywhere in G.

## Equal neighborhoods on an arbitrary host

Now assume all k selected vertices have the same open neighborhood S of size d. Suppose k ≥ 2^d/4. Let t count all original edges having at least one endpoint outside I ∪ S. This includes edges among the remaining vertices. The host has no further restrictions.

* For d ≥ 26, [TwinCost.lean](TwinCost.lean) gives t+3 ≥ m.
* For d ≥ 80, [LinearGap.lean](LinearGap.lean) gives **256(t+3) ≥ 2^d**.

In a random spanning state grant free connections within I ∪ S and call the resulting success probability R. If R = b/a with positive denominator, then 8b ≥ 2^m. For d ≥ 80 one also has 8b ≥ 2^P where

    L = 2^(d−floor(log₂ d)−7),    P = (floor(d/2)+1)L,    256P ≥ 2^d.

[LinearPrice.lean](LinearPrice.lean) proves the size estimates. Since R has denominator dividing 2^t and is at most one, the numerator bounds imply the edge bounds.

The key input is [TwinBlocks.lean](TwinBlocks.lean). With u = (1−2^(-d))^k, exact half implies 0 ≤ R u − 1/2 ≤ d (3/4)^k. The wired event depends only on the outside edges, so it is independent of non-isolation of I. The only possible loss is failure to connect S, bounded by two-edge paths through I. In particular R ≥ 1/2 and u is within 2d (3/4)^k above a/(2b). The case d ≥ 80 uses the larger diagonal parameter L in the integer separation proof. These conclusions do not cover the unrestricted unbounded-order problem.

## Verification

[Author check](outside-edges-check.txt) and [build script](outside-edges-replay.sh). From a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) using Lean 4.33.1 run `lake env bash /path/to/increments/half/outside-edges-replay.sh`. See [OriginalHalf.lean](OriginalHalf.lean) for the definition check against the [OMA statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/half-connected-spanning-subgraphs.lean) credited to @cenyejinxi.
