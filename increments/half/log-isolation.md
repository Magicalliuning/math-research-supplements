# Expected isolated vertices below log 2

Liuning Peng (Magicalliuning), with OpenAI Codex assistance. 30 December 2026.

Let G be any finite simple graph on n ≥ 4 vertices. Retain edges independently with probability one half. Write R for the probability of connectivity, and μ for the expected number of isolated vertices.

**If R ≥ 1/2, then μ = ∑ᵥ 2^(−deg v) < log 2**, with the natural logarithm. In particular this holds for [Weiss's exact half graphs](https://mathoverflow.net/questions/516850). The triangle has R=1/2 and μ=3/4. At order at least three the common upper bound 3/4 still holds. See [log_limit and half_log](SmallMax.lean) and [high_mass](RootLoss.lean).

[AllSlopes.lean](AllSlopes.lean) gives a family of integer degree constraints. For every nonnegative integer D, writing M for the number of edges,

    (D+1)n < 2M + 2^D log 2.

In particular **M ≤ 3n−6 implies n ≤ 32** under R ≥ 1/2. This consequence uses only the edge budget. It does not require a specified coloring. The bound is obtained by summing the pointwise inequality D+1 ≤ 2^(D−d) + d over the integer degrees d. These results leave the unbounded-order question open.

## Root correction

Let r be a vertex of maximum degree D. Put p = 2^(−D), xᵢ = 2^(−deg i), and P = ∏_{i≠r}(1−xᵢ). Let P′ use the same product after deleting the edges at r. By the [rooted expansion](frontier.md),

    1/2 + p P′ ≤ P.

Every non-root degree is at least two, since a factor at most 1/2 together with another factor strictly below one would contradict this inequality. For a neighbor of r the change from xᵢ to 2xᵢ costs at most a fraction 4xᵢ/3 of its factor. Therefore with S = (4/3) ∑_{i adjacent to r} xᵢ we have

    1/2 ≤ P(1−p+pS).

[RootFactor.lean](RootFactor.lean) also gives 1/2 ≤ P(1−p(2/3)^D).

## The logarithmic estimate

Suppose D ≥ 5 and μ ≥ 2/3, since a smaller μ already suffices. Write Q = ∑_{i≠r} xᵢ². For a neighbor use

    (4/3) p xᵢ ≤ (xᵢ²−p xᵢ)/2 + 2p².

For all other non-root vertices xᵢ²−p xᵢ ≥ 0. Summing gives pS ≤ (Q−p(μ−p))/2 + 2Dp² < Q/2, since (4D+1) p < 2/3. See [SquareLoss.lean](SquareLoss.lean). Taking logarithms and using log(1−x) ≤ −x−x²/2 now gives

    −log 2 ≤ log P + log(1−p+pS) ≤ −μ − Q/2 + pS < −μ.

See [LogLoss.lean](LogLoss.lean). For the remaining degrees use the grid N = 2^D μ − 1. The product P is at most (1−p)^N. Under μ ≥ log 2 the integer N is at least five for D=3 and at least eleven for D=4. The corrected product inequality rules out both possibilities. Maximum degree at most two is already impossible by the three-quarters bound.

## Context and verification

[Kao v0.2.0, §2](https://github.com/koolkao/half-connected-graphs/blob/b3377d297f48378a8538cb7d327803c33ad64bb6/NOTE.md) gives a second-moment bound of 5/4 at reliability at least half, and a Janson bound of (8/5) log 2 for exact half at order at least four. This argument builds on the [earlier partition result](cut-mass.md) and the root product idea, with the orientation context and yuka30240 attribution documented [here](frontier.md). No priority claim is made.

[Author check](log-isolation-check.txt) and [replay script](log-isolation-replay.sh). From a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) using Lean 4.33.1 run `lake env bash /path/to/increments/half/log-isolation-replay.sh`. [OriginalHalf.lean](OriginalHalf.lean) checks the definitions against the [OMA statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/half-connected-spanning-subgraphs.lean) credited to @cenyejinxi.
