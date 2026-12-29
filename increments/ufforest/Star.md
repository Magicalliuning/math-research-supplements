# Local pair witnesses on all four pinned components

Liuning Peng (@Magicalliuning), 29 December 2026 UTC. Developed and formalized with OpenAI Codex (GPT-6). Apache-2.0. This strengthens the necessary conditions in [Pivot.md](Pivot.md).

## Counting identity

Write the two marks as ab and cd. Let P be the forced forest and B the set of remaining free edges. Neither mark occurs in P or B. The four terminals are in distinct components of P. Write N, A, B₁, U for the counts of forests contained in P ∪ B together with the required marks, containing P and exactly neither, the first, the second, or both marks, respectively.

Orient the edges of B that leave the P-component of a outwards. Call this set L and write x(g) for the outside endpoint of g. Keep different edges even if their outside endpoints coincide. In the family with no marks and with a and b separated let K(x,y) count forests where x and y are in a common tree containing neither a nor b. Let K′ be the same count with cd required. Define

    T(x,y) = A K′(x,y) − U K(x,y).

Whenever A and U are positive, [exactGain](StarEnergy.lean) proves

    NU − A B₁ = ∑g T(x(g),x(g)) + ∑g ∑k T(x(g),x(k)),

with both indices over L. In particular the diagonal occurs twice. This is a discrete form of the terminal energy calculation in [Bado, Section 9](https://github.com/Hokma-edtech/correlation-negative-conjecture/blob/fe2fa5f17aab40e574c6bcdd9bc34e37cec9451d/ForestCorrelations.tex). Here both sides are cardinalities or products of cardinalities on actual labelled graph intervals. The proof uses the [first-edge bijection](Roots.md) twice and requires no differentiation, matrix stability or contraction of labels.

## Necessary simultaneous test

For a minimal violation the strict inequalities of [PivotCore.lean](PivotCore.lean) force T(x(g),x(g)) < 0 for **every** exit. Write m = |L|. There must exist two distinct exits g,k with outside endpoints x,y in different P-components, such that

    T(x,y) > 0,      (m−1) T(x,y) > −T(x,x) − T(y,y).

Summing the second comparison over ordered pairs of distinct exits proves existence by contradiction. Endpoints in the same pinned component would give T(x,y) = T(x,x). The test has to succeed for both orientations of each mark, giving four simultaneous restrictions on the same graph.

[StarFinish.lean](StarFinish.lean) proves that the remaining graph inequality under all these conditions implies the original common-cycle H2. It does not assert that the local tests alone would give a counterexample or that no graph can pass them. The task is still open.

Use `python3 replay_star.py /path/to/open-math-agents` with the checkout and environment described in [README.md](README.md). [StarAudit.lean](StarAudit.lean) requests the eight main axiom reports.

For related four-terminal inequalities see also [Bolívar Centeno, 28 December 2026, Theorem 1.2](https://doi.org/10.5281/zenodo.25731986). Its matrix is expressed in weighted terminal partition masses. The pair witnesses here concern the signed change in detached connectivity counts on individual exits of pinned components. Neither an improvement to that paper's universal approximation factor nor a priority claim is intended.
