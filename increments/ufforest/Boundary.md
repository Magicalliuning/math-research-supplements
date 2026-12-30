# What the four-terminal tests retain

Liuning Peng (@Magicalliuning), 29 December 2026 UTC. Developed with OpenAI Codex (GPT-6). Apache-2.0. This note distinguishes the partition masses, the full count response, and the response of one marked determinant.

## Partition masses and total counts

[Raw.lean](Raw.lean) uses the deletion and contraction recursion of [WordEval.lean](WordEval.lean). It counts each valid choice according to the equivalence relation it induces on the four labelled terminals. The index of an exact partition is the index of its representative in [FourFrame.lean](FourFrame.lean). The fourteen entries of a signature count legal extensions. They differ from the raw partition masses.

For two actual inputs write t for the change in the mass of 03|12. By [kernel_iff](FourKernel.lean), all optional labelled boundary extensions give equal **total forest counts** exactly when the changes follow this table.

| Exact terminal partition | Change in each mass |
|---|---:|
| Four separate terminals | 0 |
| One pair and two singletons, any of six | 0 |
| One triple and one singleton, any of four | −t |
| Two pairs, any of three | t |
| All four in one tree | t |

For the arithmetic inverse, let v be half the decoded signature. The omitted mass r of 03|12 must satisfy

    max(0,−v₁₁,−v₁₂,−v₁₃) ≤ r ≤ min(v₇,v₈,v₉,v₁₀).

The endpoints of this interval come from nonnegativity of the masses. There is no assertion that every choice in the interval is realized by a graph, or that a nonzero t can be realized for every signature. Compare [Mannens and Nederlof, Section 4](https://doi.org/10.4230/LIPIcs.ESA.2023.82) for the compatibility matrix.

## Fewer data for the determinant

The [nineteen tests](Nineteen.md) with marks 01 and 23 are strictly less discriminating than the full count response. [TwoRoutes.lean](TwoRoutes.lean) proves this using two actual labelled simple graphs. In the first, terminals 0 and 1 are linked by a path of length six. In the second, they are joined by internally disjoint paths of lengths three, two and two. The remaining terminals start isolated. Both have 63 disconnected choices for the two terminals. The totals are 64 and 114. Thus even the empty extension separates the total counts. Nevertheless all exterior extensions have identical marked slack for the two pieces. Adding 02 and 13 gives the nonzero common value 15876. See [Simple.md](Simple.md) for realization of the tests themselves without parallel edges and the precise relation with the original sign.

## A recent four-terminal matrix

Take [Bolívar Centeno, Theorem 1.2, 28 December 2026](https://doi.org/10.5281/zenodo.25731986), with ordered terminals 0,1,2,3. In the notation of that theorem, multiply the quadratic form by the square of the all-separate count D. The coefficients of the resulting binary quadratic, in order, are

    D²(n₀₁₂−ρ),   D²(2ρ−σ−τ),   D²(n₀₁₃−ρ).

The middle entry is twice the off-diagonal entry of the cleared symmetric matrix. The ingredients in [FourKernel.lean](FourKernel.lean) use raw integer counts, so the expressions have no denominators. [Center.lean](Center.lean) proves that the coefficients factor through the twelve integers of the marked-slack criterion. Thus equality on the nineteen tests forces equality of all three cleared coefficients. The formal proof here is an invariance result for this ordering and unit edge labels. It does not verify positivity, the entire weighted theorem, or the separate approximation certificate. The external Lean package has not been imported.

## Verification

Run `python3 replay_boundary.py` from this folder with Lean 4.33.1 and matching Mathlib on LEAN_PATH. [BoundaryAudit.lean](BoundaryAudit.lean) reports the axiom dependencies of the comparison, kernel, matrix and example theorems. A complete sign proof still requires the inequality on attained tuples in [Attained.lean](Attained.lean).

For an independent finite enumeration run `python3 Screen6.py` with assertions enabled. It checks the two labelled six-vertex inputs of [Examples6.lean](Examples6.lean) against all numerical tests in [PivotCore.lean](PivotCore.lean) and [StarFinish.lean](StarFinish.lean). Both pass. For instance the mass of the single pair 02 with both other terminals separate changes from 29 to 24. The four original cell counts coincide while the extension slacks are 45700 and 46748. Examples6 verifies the four-cell counts, extension slacks and non-recovery theorem in Lean. The raw mass values and numerical filter checks here have only been enumerated by the script.
