# A uniform exclusion for joins with a large independent side

Liuning Peng (Magicalliuning), with OpenAI Codex assistance. 30 December 2026.

**For every simple graph H on r ≥ 26 vertices and every k ≥ r, the join of H and an independent set of size k is never half-connected.** If H is a clique the conclusion holds for all k ≥ 0 in this range of r. In the join all rk edges between the sides belong to the host graph. Each edge is then retained independently with probability one half. See [no_large_join and no_large_split](JoinWindow.lean).

This goes beyond the earlier [proper-partition exclusions](exact-2adic.md) and covers the large base orders left by the [split-graph residue tests](split-mod48.md). It places no coloring or regularity assumptions on H. It leaves the [unbounded-order problem](https://mathoverflow.net/questions/516850) open.

## The arithmetic gap

Take successive integers p and q = p+1. Let m be an even nonnegative integer below k and let L be at least both q+1 and k. Let a,b be nonnegative integers with b positive. [PowerGap.lean](PowerGap.lean) proves that whenever

    2b binom(k+m,2m+1) < q^(m+1),      a/b ≤ (p/q)^k,

we have the strict gap

    (p/q)^k − a/b > 1 / (2b L^(2m+2)).

The application to [Philip Weiss's question](https://mathoverflow.net/questions/516850) takes q = 2^r. The probability that k independent vertices of common degree r are all non-isolated is precisely (p/q)^k. This observation by itself does not determine the connected count.

## Method and attribution

The binomial Padé identity is classical. See Bennett, Filaseta and Trifonov, [Yet another generalization of the Ramanujan–Nagell equation](https://doi.org/10.4064/aa134-3-2), *Acta Arithmetica* 134 (2008), 211–217, [Lemma 2.1](https://www.impan.pl/shop/en/publication/transaction/download/product/82031#page=2). Here the proof and estimates use a table of nonnegative integers. The article concerns a different problem. We make no claim of priority for the approximation method.

The integer w(i,j,l) in [PowerTable.lean](PowerTable.lean) represents the coefficient of degree l in (1−qz)^(-i)(1−pz)^(-j). The proof works by two Pascal recurrences and never invokes power series. From q−p = 1 we obtain

    w(i+1,j+1,l) + p w(i,j+1,l) = q w(i+1,j,l).

Set l = k−m−1 and R = w(m+1,m+1,l). Recursing to the boundaries gives integers A,B satisfying

    R = q^k A − p^k B,    0 ≤ B ≤ L^(2m+2),
    0 < R ≤ q^l binom(k+m,2m+1).

The sign uses even m. The identity and coefficient bounds are proved in [PowerCertificate.lean](PowerCertificate.lean). Hence the integer bA−aB equals

    b R/q^k + b B ((p/q)^k − a/b).

It is positive, and its first summand is strictly below 1/2. The gap follows. This also covers a=0 and m=0 under the displayed hypotheses.

## Passing from powers to actual graphs

Write q = 2^r and u = (1−1/q)^k. If R is the all-terminal reliability of the join, [window](JoinWindow.lean) proves

    u − r (3/4)^k ≤ R ≤ u.

Indeed all k added vertices must be non-isolated, an event of probability u. This condition suffices as soon as the original r vertices can all be reached from one of them. For each pair consisting of the root and another original vertex, each new vertex independently gives a two-edge connection with probability 1/4.

Suppose R = 1/2. The upper bound gives k ≤ q by the elementary power estimate in [DyadicTune.lean](DyadicTune.lean). For k ≥ r, the error is at most 1/4. Bernoulli's inequality then gives q ≤ 4k. For a clique base the same lower bound on k follows at every k from the internal clique estimate r (3/4)^(r−2).

Set m = 2^(floor(r/2)+3) and L = 2q. The factorial and power estimates in [PowerSize.lean](PowerSize.lean) and [PowerBarrier.lean](PowerBarrier.lean) imply a more general conclusion. For q/4 ≤ k ≤ q, if a/b with b positive lies in

    [u − 2r (3/4)^k, u],

then 4b ≥ 2^m. The rational 1/2 cannot lie in this interval. This uses the exact integer gap, including its nonzero sign. A real-valued approximation alone would not exclude equality.

## Reproduction

[Author verification](power-separation-check.txt) and [standalone build order](power-separation-replay.sh). Run `lake env bash /path/to/increments/half/power-separation-replay.sh` from a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with Lean 4.33.1. The arithmetic lemmas require no graph assumptions. The graph proofs reuse the signature of [Stars.attach](StarExtension.lean) and the [independent-star probability estimate](StarProbability.lean). [OriginalHalf.lean](OriginalHalf.lean) checks the target definitions against the [upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/half-connected-spanning-subgraphs.lean) credited to @cenyejinxi.
