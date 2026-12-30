# From unit labels to real-weight matching tests

Liuning Peng (@Magicalliuning), developed with OpenAI Codex (GPT-6), 30 December 2026. Apache-2.0 for these files.

## Provenance and scope

The series and parallel approach to weighted forest inequalities is known. In particular [I. Kortchemski, 14 December 2026, Theorem 1.3](https://hexagonmath.org/2612.02155v1) gives a reduction involving even simple cubic bipartite graphs of high girth. See [effective path weights](https://github.com/igor-kortchemski/large-fugacity-spanning-forests/blob/f342c67e4742727f5d09ea941d9eff7216b51d15/LargeFugacity/EffectivePath.lean) and [the approximation proof](https://github.com/igor-kortchemski/large-fugacity-spanning-forests/blob/f342c67e4742727f5d09ea941d9eff7216b51d15/LargeFugacity/CoreApproximation.lean). This independent formalization relates the specific Left to Solve simple graph count to the weighted tests in this directory. It makes no claim of priority for universality of the weighted inequality.

[Subdivision.lean](Subdivision.lean) assigns each optional label a common activity z. The marked edges remain forced or absent in each count. At z = 1 the earlier wiring argument gives the sign from the unweighted conjecture even when optional labels are repeated. Subdividing every optional label into two edges through a private vertex transfers the sign from z to

    z²/(1+2z).

Both single-edge choices and the empty choice leave the old endpoints disconnected along this path. Their combined weight is 1+2z. Using the whole path contributes z² and joins the endpoints. For m optional labels this clears a common factor (1+2z)^m from all four counts.

[UniformLabels.lean](UniformLabels.lean) proves that n labels of weight z on an unordered pair give activity nz. [RealWeights.lean](RealWeights.lean) obtains positive mesh sizes zₙ ≤ 1/(n+1) by iterated subdivision. Replacing each activity w by zₙ times the floor of w/zₙ gives an error less than zₙ. Every weighted forest count is a finite sum of products, so continuity passes the inequality to the limit. The two marks may be any distinct nonloops.

[RealGrid.lean](RealGrid.lean) and [JoinGrid.lean](JoinGrid.lean) describe the consequence for [batch 408653](https://github.com/lefttosolve2/open-math-agents/pull/408653). Its second hypothesis for all finite orders is equivalent to the original simple graph conjecture and to the universal [grid criterion](Grid.md) on zero-terminal-weight backgrounds. In particular this second hypothesis suffices by itself if expanding the graph is allowed. The first hypothesis of the batch serves the different purpose of preserving the exact quotient order and fixing the activities outside the four terminals. The equivalences do not settle the sign.
