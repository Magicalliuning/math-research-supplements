# Testing equality of the marked forest determinant by 19 extensions

Liuning Peng (@Magicalliuning), 29 December 2026 UTC. Developed with OpenAI Codex (GPT-6). Apache-2.0.

## Statement

Fix four distinct labelled terminals 0,1,2,3, and reserve 01 and 23 as the marked edges. For an unmarked piece let N, A, B, U count subsets accepting respectively no marks, the first, the second and both. Write Δ = AB − NU. Every edge instance has its own label, so this also defines Δ after adding parallel contacts. For simple combined lists [realDefect](FourSlack.lean) gives the SimpleGraph edge-subset interpretation.

The following three tests on two pieces are equivalent.

1. They have identical Δ after **every** exterior extension through the four terminals. Exterior vertices and edges can be arbitrary. In Lean the two pieces are lists on one ambient type and an exterior can meet their vertex supports only through the terminals.
2. They have identical Δ after the following 19 labelled extensions. Start with two grids. In each grid independently add 0, 1 or 2 copies of each of the two indicated contacts. Grid one uses 02 and 13. Grid two uses 03 and 12. Count the empty extension once. The last two extensions add 02 and 03 together, or 02 and 12 together, once each.
3. They have the same 12 integers in [compact](DetectDefs.lean).

[panel_iff and compact_iff](Nineteen.lean) are the precise theorems. The comparison is of the **value** of the determinant. Equality of signs alone is not tested. There is no minimality claim for 19 or 12. These results do not prove nonnegativity.

## Mechanism

Use the [14 probe counts](Four.md), indexed from zero. Let d, p, q be counts 13, 7, 9. The empty forest contributes to d because probe 13 is a tree and the terminals are distinct. Forcing 01, respectively 23, acts linearly by E, respectively F. Both square to zero. In particular, a copy parallel to a mark changes some counts while preserving Δ. Define the cleared expression

    d² X − d q E X − d p F X + p q E F X.

It has zero entries at 7 and 9. Its determinant is d⁴Δ. The identity [shiftThrough](Context.lean) lets this expression be formed on either side of gluing, keeping d, p, q fixed from the original piece. The same clearing factor d is recoverable from the tests, so equality after gluing follows by cancellation.

In each optional contact direction the second difference of Δ gives twice the forced determinant. Taking two such differences on the 02,13 grid recovers four times d². The remaining test combinations determine the other entries by [the polynomial identities](DetectProof.lean) and [integer reconstruction](Recover.lean). No interchange of a negative formal weight with an actual forest measure is required.

## Background and verification

The underlying compatibility matrix method is due to [Mannens and Nederlof, Section 4](https://doi.org/10.4230/LIPIcs.ESA.2023.82). Compare the formal cancellation of parallel factors in [Bado, Section 6](https://github.com/Hokma-edtech/correlation-negative-conjecture/blob/fe2fa5f17aab40e574c6bcdd9bc34e37cec9451d/ForestCorrelations.tex), the direct activity formulas in [Triangle removal, Sections 2 and 5](https://github.com/Hokma-edtech/correlation-negative-conjecture/blob/fe2fa5f17aab40e574c6bcdd9bc34e37cec9451d/Submission.tex), and four-terminal work of [Schubr](https://research.luminaryoddities.org/LO-2026-0176), [Titov](https://github.com/OpenRSI-Foundation/physics-commons/issues/1068) and [Bolívar Centeno](https://doi.org/10.5281/zenodo.25731986). The recovery question grew out of [two graph tests](Probe.md). No claim of priority is made.

In the folder with the sources, run `python3 replay_panel.py` with Lean 4.33.1 and compatible Mathlib on LEAN_PATH. [PanelAudit.lean](PanelAudit.lean) requests the key axiom reports. Every finite table identity is checked in Lean.
