# Excluding bridges in the unmarked graph

Liuning Peng (@Magicalliuning), 29 December 2026 UTC. Prepared with OpenAI Codex (GPT-6). Apache-2.0. This develops [the integer reduction](README.md) and [the pinned-root theorem](Roots.md). The full conjecture remains open.

## A local count inequality

Use n, a, b, u for the four conditional counts in the order 00, 10, 01, 11 and r, s, t, h for the subcounts containing a particular free edge g. The forced forest P is permitted throughout. For **any** such instance the counts satisfy

    u + 2r ≤ n + s + t.

In the pool with g removed, let E(K) consist of the forests that admit the set K together with P. The union of E(ef) and E(g) lies in E(∅). Their intersection lies in the union of E(eg) and E(fg), by exchange. Their two latter sets have intersection containing E(efg). Adding these three bounds gives the claim. [Pivot.lean](Pivot.lean) proves exchange directly from reachability and performs the finite counting.

## The stricter obstruction

Suppose there is a violation in a minimal labelled interval as in Pressure.lean. Then x = ar − ns and y = br − nt are positive. Suppose 2r = n. Every valid choice avoiding g admits g. A maximal forest extending P witnesses every connection in the background with g deleted. Hence the ends of g are disconnected there. The strict loss x > 0 means adding e can join those ends. The ends of e must themselves have been disconnected before adding e, so a − s = r. Similarly b − t = r. The local inequality gives u ≤ s + t and hence

    ab − nu ≥ (r − s)(r − t) > 0.

This rules out every bridge **after both marks have been removed**, even if it is on a cycle in the original graph. For example, take the background path c–a–d–b with marks ab, cd and g = ad. The four counts are 8, 6, 6, 4 and the subcounts are 4, 2, 2, 1. The lower bound is attained.

A second argument exchanges labels made parallel by P. If s were zero then e and g would be interchangeable, contradicting y > 0. Symmetrically t is positive. The integer bounds give strict inequalities at the two remaining corners. In particular 2r < n, 2s < a, 2t < b, 2h < u, and all four gradients are strictly positive. The count h may be zero. Failure also requires

    (n−a)(n−b) < n[(n−r−a+s) + (n−r−b+t)]

at every free edge. The terms in brackets are the two blockage counts after deleting g.

[PivotCore.lean](PivotCore.lean) gives the residual proposition Core and proves that it implies the original common-cycle H2. This is a necessary restriction on a minimal obstruction. It is not an unconditional sign for all graphs passing the tests. Compare the weighted extremal arguments of [Bado, Sections 3–4](https://github.com/Hokma-edtech/correlation-negative-conjecture/blob/fe2fa5f17aab40e574c6bcdd9bc34e37cec9451d/Submission.tex) and [Titov's separated networks](https://github.com/OpenRSI-Foundation/physics-commons/issues/1068). No claim of priority for excluding a particular graph family is made.

Run `python3 replay_pivot.py /path/to/open-math-agents` with the checkout and Lean environment in README.md. PivotAudit.lean checks the eight named results, including the conditional theorem original.
