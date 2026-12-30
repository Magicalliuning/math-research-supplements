# Separation and specified-root attachment

Liuning Peng (@Magicalliuning), 29 December 2026 UTC. Prepared with OpenAI Codex (GPT-6). Apache-2.0. Companion to [the integer reduction](README.md).

## Statement

Fix a finite vertex set, a set P of forced edges and a pool B of optional edges. Count forests containing P and contained in P ∪ B. Write Z(S) for the number in which distinct members of S lie in distinct trees. For a test vertex i, write A(S,i) for the subcount in which i is disconnected from every root in S, and M(S,y,i) for attachment to the particular root y in S.

[RootStep.lean](RootStep.lean) proves both inequalities for j outside S, without positivity assumptions on the denominators.

    Z(S) A(S+j,i)   ≤ Z(S+j) A(S,i)
    Z(S) M(S+j,y,i) ≤ Z(S+j) M(S,y,i)      for y in S

When i can avoid the roots, delete the first optional edge leaving the fixed P-component of i on the path to y. This gives a disjoint sum of attachment counts with i added as a root. The edge labels stay distinct even after pinning. The recursion simultaneously compares avoidance and attachment by descending induction on the number of vertices outside S. In the forced case an attachment that survives has its link to the old root already in P.

## Consequences and limits

[RootPair.lean](RootPair.lean) transfers this to two distinct marked edges with one endpoint of each in the same pinned tree. [RootApply.lean](RootApply.lean) proves the incident blocked-count hypothesis of [PR 287233](https://github.com/lefttosolve2/open-math-agents/pull/287233) and the pinned H1 of [PR 400119](https://github.com/lefttosolve2/open-math-agents/pull/400119). The latter does not need the quantitative tests. The theorem sameCycleOfRemaining reduces the previous common-cycle step to **one open hypothesis** in Pressure.lean, namely H2 with no pinned connection across the two marks. No claim of a general sign or of mathematical priority is made.

The incident sign was known, including [Purbhoo, Theorem 1.2](https://arxiv.org/abs/2612.21051). The proof is inspired by [Bado, Cycle bounds, Section 3](https://github.com/Hokma-edtech/correlation-negative-conjecture/blob/fe2fa5f17aab40e574c6bcdd9bc34e37cec9451d/CycleBounds.tex). It uses separate attachment counts and a first-edge bijection in place of an explicit cycle expansion. It does not formalize the stronger weighted path bound. The reachability and blocked-count helpers adapt [earlier supplementary code](https://github.com/Magicalliuning/math-research-supplements/tree/32736ff64802eba71896b3623822ed610769d188/partial-results-20261228/forests).

## Reproduction

Use the upstream revision and Lean 4.33.1 environment described in [README.md](README.md). Run `python3 replay_roots.py /path/to/open-math-agents` from this folder. The clean author run rebuilt the dependency chain and all root modules, then checked the nine axiom reports in RootAudit.lean. Each listed theorem used only propext, Classical.choice and Quot.sound.
