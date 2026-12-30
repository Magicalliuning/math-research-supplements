# From pinned forest counts to weighted matching tests

Liuning Peng (@Magicalliuning), 30 December 2026. Developed with OpenAI Codex (GPT-6), building on the author's Antigravity drafts BadoMatchingGraph and H2MatchingBridge and the earlier signed-count and reachability proofs. Apache-2.0 for these files.

## Scope

The [original conjecture](https://www.openproblemgarden.org/op/negative_association_in_uniform_forests) concerns a uniformly chosen acyclic edge subset, including the empty one. Here the starting point is the pinned comparison in [reduction 403510](https://github.com/lefttosolve2/open-math-agents/pull/403510). Its large case requires at least six components of the forced forest. The pinned comparison additionally has strict pivot and exit tests. The reduction here works without requiring those tests.

For nonnegative weights on unordered pairs write Z(Q) for the sum of products over all loopless sets F disjoint from Q such that Q ∪ F is acyclic. The forced edges Q contribute no multiplicative weight. The sign in question is the sign of

    Δ(e,f) = Z({e}) Z({f}) − Z(∅) Z({e,f}).

For the conditional reduction it suffices to prove Δ ≥ 0 on a set of at least seven vertices with natural-number weights, four distinct terminals and zero weights on all six terminal pairs. This remaining hypothesis is called ShieldSign. It is implied by the H2_matching hypothesis of the earlier draft. No proof of ShieldSign is claimed here.

## Why the reduction works

* A map π represents a forced forest P when two vertices have the same image exactly when they are connected in P. The codomain may contain spare vertices. The theorem contraction counts forests after pushing the optional edges forward. A loop in the image is discarded. A pair of parallel edges contributes two possible single choices and cannot contribute a double choice. The weight on each unordered pair is the number of labels mapping to it. The statement also handles multiple forced pairs, provided their images are distinct nonloops. Its induction adds one optional label at a time.
* The four counts entering Δ transform together. Removing weights parallel to either mark leaves Δ unchanged. This is a determinant identity and need not preserve each count.
* For a fresh v, replace mark xy by xv and add optional yv of activity r. For each of the two choices Q of whether the other mark is required, the old two counts U = Z(Q), V = Z(Q ∪ {xy}) become (1+r)U and U+rV. Thus Δ is multiplied by r(1+r).
* Apply this operation twice, with unit activities, to put the second mark in the middle of a three-edge path. Both new endpoints then have zero cross weights to the first mark. The determinant is exactly four times its original value. Two new vertices carry the path and a third isolated vertex makes the same statement applicable down to a four-component quotient.

This argument changes the order of the graph. It does not verify the separate fixed-order shrinking argument of [Bado, Section 3](https://github.com/Hokma-edtech/correlation-negative-conjecture/blob/fe2fa5f17aab40e574c6bcdd9bc34e37cec9451d/Submission.tex). It makes no claim of mathematical priority for the classical series and parallel identities. The real-weighted matching hypotheses are sufficient conditions, not a solution of either remaining weighted sign problem.

## Replay

With Lean 4.33.1 and Mathlib matching [this upstream revision](https://github.com/lefttosolve2/open-math-agents/tree/6e465b48d2cfc7ffe9b22b0a9505328df9a7a2c2) available on LEAN_PATH, copy the two Lean files into an empty directory and run

```sh
lean -j1 -R . -o ProjectedMatching.olean ProjectedMatching.lean
LEAN_PATH=".:$LEAN_PATH" lean -j1 Certify.lean
```

The author-side clean build checked the 14 declarations in Certify. Their reported dependencies are confined to propext, Classical.choice and Quot.sound. The statement with a single remaining hypothesis is supplementary work. The Left to Solve reduction format requires two to four separate smaller steps in one file. This package does not claim a platform result.

## Related results

[Purbhoo, 13 December 2026](https://arxiv.org/abs/2612.21051v1) settles incident marks. [Kortchemski](https://hexagonmath.org/2612.02026v1) gives conditional four-terminal inequalities and an approximate bound. See also [the prior reductions and series tools](https://github.com/Magicalliuning/math-research-supplements/tree/13f59898e271c5ceff2153e8d7df92c8b75d5f54/increments/ufforest). The claim here concerns the explicit transformations of the determinant and their Lean implementation. No priority claim is made for reducing weighted signs to restricted graph classes.

## Connecting to the upstream statements

[MainLink.lean](MainLink.lean) proves five additional declarations, checked by [FullAudit.lean](FullAudit.lean). Both the small and large leaves of [403510](https://github.com/lefttosolve2/open-math-agents/pull/403510) follow from ShieldSign. For the joined case the argument uses the earlier [incident result](https://github.com/lefttosolve2/open-math-agents/pull/400231). The proof then invokes the reductions back through [400119](https://github.com/lefttosolve2/open-math-agents/pull/400119) to the [same-cycle comparison](https://github.com/lefttosolve2/open-math-agents/pull/287233). The last comparison is conditional. These deductions do not rely on a pending proof of the small case.

To replay, run `python3 verify.py` in this directory for the standalone declarations. Add the root directory of a checkout of [lefttosolve2/open-math-agents at 6e465b4](https://github.com/lefttosolve2/open-math-agents/tree/6e465b48d2cfc7ffe9b22b0a9505328df9a7a2c2) as the first argument to include the upstream comparison. This reads seven upstream modules and the proof of the incident case, removes the original conjecture declaration and substitutes its type at the sole use of that declaration. The definition of numForests and all intermediate mathematical statements stay unchanged. The replay writes only to a new temporary directory. It requires the same Lean and Mathlib environment as above.

For an earlier formal treatment of contraction, see [Kortchemski, labelled edge contraction, 14 December 2026](https://github.com/igor-kortchemski/forest-correlations/blob/44cb4121aca1031932982aed7d6b3426ac37c440/ForestCorrelations/Forest/Contract.lean). That development retains the individual surviving labels under contraction of an edge. Here a single quotient by the components of a forced forest collects parallel optional labels into integer multiplicities. The bridge is independently formalized in the upstream simple graph vocabulary.

## Equivalence for arbitrary finite simple graphs

[Converse.lean](Converse.lean) proves `ForestStability.forest_iff`. The original universal simple-graph inequality holds **if and only if** ShieldSign holds. The first proposition uses the upstream numForests definition and the same universal binders on V, G, e and f as [the problem statement](https://github.com/lefttosolve2/open-math-agents/blob/6e465b48d2cfc7ffe9b22b0a9505328df9a7a2c2/statements/opg-negative-association-in-uniform-forests.lean). The second tests only natural-number weights on at least seven vertices and forbids all six terminal weights. Both remain open.

The implication from ShieldSign uses the pinned inequality with no prescribed forest. Incident marks are covered separately. For the converse, [WordRealize.lean](WordRealize.lean) represents each integer weight by that many distinct optional edge labels, ignoring diagonals. Forcing two copies of a label's unordered pair makes the count zero. The earlier [wiring identity](../Wires.lean) replaces each optional label by three paths of length two, with a separate private interior vertex for each path. For a list of length m this multiplies each of the four extension counts by the same positive number 27^m. The resulting graph is simple and the sign is unchanged. The proof concerns integer activities. It uses no density claim for real activities.

To check the equivalence, keep the containing `ufforest` directory intact and run `python3 verify.py UPSTREAM --equivalence`, replacing UPSTREAM with the checkout described above. [assemble.py](assemble.py) assembles the required earlier results from the parent directory. [FurtherAudit.lean](FurtherAudit.lean) checks six additional declarations. The clean author run reported only the three standard axioms across all 25 checks. See also the broader graph class reductions in [Negative correlation at large fugacity](https://aixiv.online/abs/2612.04897). The equivalence here uses the explicit six-zero terminal test.

## Fixed-order reduction submitted to Left to Solve

[Entry.lean](Entry.lean) is the exact file submitted in [batch 408653](https://github.com/lefttosolve2/open-math-agents/pull/408653) for the large pinned-disjoint step. The submission is a reduction. Its two inputs are an incident direction satisfying a [three-value certificate](FixedOrder.md) and the sign on matching cross support. Both use nonnegative real weights on at least six vertices. After projecting to the components of the forced forest the proof keeps the vertex set fixed. This route uses neither fresh vertices nor the integer-weight hypothesis of forest_iff.

For a local replay run `python3 verify.py UPSTREAM --entry` with the checkout specified above. This compiles the submitted file with both implicit-variable options disabled and runs [EntryAxioms.lean](EntryAxioms.lean). The separate author check also ran the upstream static linter and statement guard on the exact target. See the batch for the platform verdict.

## Real weights and matching grids

[RealScope.md](RealScope.md) describes the transfer from the original sign to arbitrary real activities via repeated subdivision. [RealGrid.lean](RealGrid.lean) proves both the equivalence to the universal [nine-value grid test](Grid.md) and the equivalence to the second hypothesis of the fixed-order reduction by itself, when passing between arbitrary orders. To replay all these deductions run `python3 verify.py UPSTREAM --real` from this folder with the containing ufforest directory intact. The comparison with the submission imports the exact file in this folder and does not depend on the PR being merged.
