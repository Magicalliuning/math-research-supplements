# Four-terminal forest gluing by fourteen integer counts

Liuning Peng (@Magicalliuning), 29 December 2026 UTC. Developed with OpenAI Codex (GPT-6). Apache-2.0.

## Scope

This is a formalization of a four-terminal compatibility computation with an application to the two-edge correlation determinant. The rank phenomenon is known. See [Mannens and Nederlof, ESA 2023, Section 4](https://doi.org/10.4230/LIPIcs.ESA.2023.82), in particular their small compatibility matrices. The [earlier probes](Probe.md) show why storing only the four marked counts fails. Related forest interface work includes [Schubr](https://research.luminaryoddities.org/LO-2026-0176), [Titov](https://github.com/OpenRSI-Foundation/physics-commons/issues/1068), [Bado](https://github.com/Hokma-edtech/correlation-negative-conjecture/blob/fe2fa5f17aab40e574c6bcdd9bc34e37cec9451d/Submission.tex) and [Bolívar Centeno](https://doi.org/10.5281/zenodo.25731986).

Label the distinct boundary vertices 0,1,2,3. Each coordinate counts the acyclic subsets of the optional edges which remain acyclic after adding all edges of a probe. Two occurrences of the same edge are separate labels. Adding an edge whose endpoints are already connected is forbidden, including a second copy. The comparisons with SimpleGraph counts require duplicate-free loopless combined lists.

| Index | Required probe |
|---|---|
| 0 | Empty |
| 1–6 | Respectively 01, 02, 03, 12, 13, 23 |
| 7–10 | Respectively 01+02, 01+03, 02+03, 12+13 |
| 11–12 | Respectively 01+23, 02+13 |
| 13 | 01+02+03 |

A probe that makes 03+12 is recovered as the sum of coordinates 7–10 minus 11, 12 and 13. These are probe responses, not exact masses of the fifteen partitions.

## What Lean checks

* [WordTrace.lean](WordTrace.lean) proves replacement of any forced exterior forest by a representative of its boundary partition. Cyclic exteriors contribute zero.
* [FourFrame.lean](FourFrame.lean) proves exhaustiveness of the representatives and the linear relation. [FourClose.lean](FourClose.lean) proves that equality on the fourteen probes is equivalent to equality of total counts after every optional labelled boundary extension. It also preserves counts under gluing arbitrary graphs through just those four vertices, including simultaneous forced edges on the exterior side.
* [FourMatrix.lean](FourMatrix.lean) verifies twice the inverse of the 14 × 14 compatibility submatrix and independence over integers on the labelled test rows. This dimension statement concerns linear response data. It makes no minimality claim about nonlinear encodings or the sign alone.
* [FourGlue.lean](FourGlue.lean) constructs an integer product. For graphs with signatures X and Y, its value is exactly four times the signature of their union. This common factor clears two inverse matrices. The proof allows both pieces to have arbitrary interiors, including components meeting all four terminals. All endpoints shared by the two sides must lie in the specified boundary.
* [FourSlack.lean](FourSlack.lean) proves the exact determinant for marks 01,23. It is X₁X₆ − X₀X₁₁. The product of the two input signatures gives sixteen times the glued determinant. Its sign is unchanged.

The remaining task is to prove nonnegativity on **realizable** signatures or exhibit a violating graph. A table of arbitrary integers is not a graph certificate. Use `python3 replay_four.py` in this directory with Lean 4.33.1 and matching Mathlib on LEAN_PATH. The checker rebuilds all local dependencies before running [FourAudit.lean](FourAudit.lean).
