# Two failures of four-cell compression

Liuning Peng (@Magicalliuning), 29 December 2026 UTC. Prepared with OpenAI Codex (GPT-6). Apache-2.0.

These tests concern recoverability of counts after changing the graph. Both pairs satisfy the conjectured sign in the original instance and after the extension.

## The test

Fix labelled marks 01 and 23. For an unmarked edge list L, write (N,A,B,U) for the counts of subsets of L which remain acyclic upon forcing, respectively, no marks, 01, 23, or both. The full counting slack is AB − NU by cancellation. Extend L by the same two-edge path 06, 62. Vertex 6 starts isolated, so the inputs have only six active vertices. All tested lists are simple and avoid the two marks.

| Input | Before extension | After extension | New slack |
|---|---|---|---:|
| base | (722,292,326,126) | (2410,948,1060,398) | 45700 |
| swapped | (722,292,326,126) | (2434,958,1060,398) | 46748 |
| left | (112,66,66,36) | (385,219,219,115) | 3686 |
| right | (112,66,66,36) | (385,219,219,117) | 2916 |

The first two graphs differ by exchanging terminals 2 and 3. Their marked edge sets agree. The extension singles out vertex 2, making the labelling essential. The other pair gives a stronger obstruction. Even together with the new total and the two new one-mark counts, the old four counts cannot determine the new joint count. [Examples6.lean](Examples6.lean) gives all four edge lists and proves both non-recovery statements.

## Semantics and scope

[WordEval.lean](WordEval.lean) carries an equivalence relation as the state. An optional edge has a deletion branch and, exactly when its ends are apart, a contraction branch. A forced probe uses the latter branch only. Every occurrence has a separate label. In particular a forced second parallel edge contributes zero. [WordGraph.lean](WordGraph.lean) and [WordSemantics.lean](WordSemantics.lean) connect the computation with SimpleGraph.fromEdgeSet acyclicity and ncard under the simplicity conditions. [WordMachine.lean](WordMachine.lean) verifies the executable component recolouring rule. [WordCompose.lean](WordCompose.lean) proves that equality on all forced probes suffices for equality under arbitrary lists of optional edges on the same interface. The number of labels is unrestricted.

The test design follows the comparison method in the shared SevenProbe experiment on protocol charges, inspired by [OpenAI, Synthetic Arithmetic Cohomology I](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L33634-L33682). No code from that library is imported. Its [forest bound](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L6425-L6455) concerns cuts and cohomological degrees. Related interface methods include [Schubr](https://research.luminaryoddities.org/LO-2026-0176), [Titov](https://github.com/OpenRSI-Foundation/physics-commons/issues/1068), [Bado](https://github.com/Hokma-edtech/correlation-negative-conjecture/blob/fe2fa5f17aab40e574c6bcdd9bc34e37cec9451d/Submission.tex) and [Bolívar Centeno](https://doi.org/10.5281/zenodo.25731986). No claim of priority is made.

Run `python3 replay_probe.py` in this directory with Lean 4.33.1 and matching Mathlib on LEAN_PATH. The statements in ProbeAudit.lean are kernel checked. The sources do not depend on a pending submission.
