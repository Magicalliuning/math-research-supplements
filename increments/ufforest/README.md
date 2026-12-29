# Four integer bounds for a minimal forest obstruction

Liuning Peng (@Magicalliuning), 29 December 2026 UTC. Developed and formalized with OpenAI Codex (GPT-6). Apache-2.0 for these files. No claim of priority for the underlying covariance identities.

**Status.** A conditional Lean 4 reduction to two inequalities on actual finite graph counts. Both remain open in this file. The target is [the disjoint common-cycle step](https://lefttosolve.com/p/opg-negative-association-in-uniform-forests.R1.H2.R1.H1.R1.H2.R1.H2), after [PR 287233](https://github.com/lefttosolve2/open-math-agents/pull/287233). The [source conjecture](https://www.openproblemgarden.org/op/negative_association_in_uniform_forests) concerns all acyclic edge sets including the empty one. The Lean target takes distinct edges of a finite simple graph. Empty and singleton forests ensure positive denominators. On the 4-cycle, opposite edges give 3 × 15 < 7 × 7.

## What the reduction proves

Fix a forced edge set P and a disjoint set B of available background edges. Count subsets of B that remain forests together with P and the prescribed marks. All other edges are absent. In order 00, 10, 01, 11 write these counts as n, a, b, u. For a background edge g use r, s, t, h for the corresponding counts requiring g. This retains the original labels after pinning, including parallel edges in a contraction.

Starting from any failure, minimize |B| over all such choices **including changes of marks** in the same graph. Thus the witness need not have the original marked pair. All six faces obtained by fixing one of the three bits e, f, g have the desired sign for the other two. No maximization over real activities is needed.

Put D = n(⌊ab/n⌋ + 1) − ab, the smallest possible strictly positive integer excess nu − ab at fixed n, a, b. Every remaining g must have r > 0 and each of r, s, t, h at most half the corresponding count. Write

    X = ar − ns       Y = br − nt
    L = su − ah       M = tu − bh

Then X and Y are strictly positive, L and M are nonnegative, and all four tests hold simultaneously for every g.

    XY ≥ r(n−r) D        XL ≥ s(a−s) D
    YM ≥ t(b−t) D        LM ≥ h(u−h) D

For example, with p = st − rh and q = (a−s)(b−t) − (n−r)(u−h),

    XY − r(n−r)(nu−ab) = n((n−r)p + rq).

The other three identities use (a,s), (b,t), (u,h) in place of (n,r) on the right and the corresponding products on the left. The six face signs give p,q ≥ 0 and X,Y,L,M ≥ 0. Downward closure handles zero cells. The two hypotheses ask for nu ≤ ab only on graph intervals passing all the tests, separated according to whether P connects a vertex of one mark to a vertex of the other. This second case includes arbitrary components meeting all four terminals.

The source of the final blocked-count cancellation is the [earlier reduction](https://github.com/lefttosolve2/open-math-agents/pull/271826) with the deletion bijection adapted from [UFCounts](https://github.com/Magicalliuning/math-research-supplements/blob/32736ff64802eba71896b3623822ed610769d188/partial-results-20261228/forests/UFCounts.lean). Compare [Çiçeksiz and Ravichandran](https://arxiv.org/abs/2610.00549) for the connectivity formula, [Purbhoo](https://arxiv.org/abs/2612.21051) for incident edges, [Schubr, edition 22](https://research.luminaryoddities.org/LO-2026-0176) for exterior restrictions, and [Bado, Section 4](https://github.com/Hokma-edtech/correlation-negative-conjecture/blob/fe2fa5f17aab40e574c6bcdd9bc34e37cec9451d/Submission.tex) for weighted extremal constraints. The integer test and its Lean proof use none of these analytic results.

## Replay

Use a Lean 4.33.1 environment with matching Mathlib in LEAN_PATH. With a local checkout of [open-math-agents](https://github.com/lefttosolve2/open-math-agents/tree/c8d99815a72d7ecbd50ae9753bad79b1a5e45cc4) at the linked commit, run `python3 replay.py /path/to/open-math-agents`. Only five upstream files are needed. The script removes the unproved root declaration and inlines its statement in the first reduction. All imported local files then compile from source. Audit.lean prints the axiom dependencies. The clean author check used just propext, Classical.choice and Quot.sound. The two residual inequalities are explicit arguments of the theorem.
