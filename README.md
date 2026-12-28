# Mathematical research supplements • December 2026

Liuning Peng · [ORCID](https://orcid.org/0009-0004-2819-1782) · 28 December 2026

This collection pairs research notes with their proofs, numerical certificates and verification limits. The first table links to material included here. The second points to companion repositories so that shared proofs can be cited at their original locations.

[Early Lean archive](formal-archive-202612) · [Four partial formalizations](partial-results-20261228) · [29 December working papers and checks](research-20261229) · [Ongoing Lean results](increments)

## New material in this collection

| Subject | Result | Evidence and limits |
| --- | --- | --- |
| [Delacorte score](delacorte) | For every square board of side at least three, a fixed pair of label and cell permutations preserves all layout scores precisely when the two weight tables are preserved separately. | Five Lean modules, a clean build and kernel replay. The optimization problem is separate. |
| [Convex stability](convex-stability) | Quantitative perturbation bounds in the plane, dimension four and odd dimensions, plus simultaneous zero-sum and gauge constraints. | [Twelve-page Chinese paper](convex-stability/stability.pdf) with links to the eleven supporting Lean statements. |
| [Two qutrits](two-qutrits) | Two-eigenvalue families of multiplicities 2, 4, 5, 6 and 7. | Separate written and Lean arguments. Ranks four and five use native evaluation. See the [credit and trust notes](two-qutrits#credit-and-scope). The general spectral question remains open in this work. |
| [Sixth powers](sextic) | Elementary descent for the minus-sign prime-power trinomial and quantitative extensions. | [Extended paper](sextic/main.pdf) and LaTeX. The classification follows from earlier results of Luca and Szalay. |
| [Half-connected graphs](half-connected) | Nonisomorphic equal-edge pairs through order 25 and a strict bound for the two-component probability. | Finite examples, 74 Lean modules and supporting arguments. The question of arbitrarily large orders remains open. |
| [Ternary square shifts](ternary-squares) | Local obstructions and precise first forbidden digits in specified families. | 157 Lean modules and a reduction. A402459 R2.H1 remains open. |
| [Thirteen-vertex polyhedra](thirteen-vertices) | A filter on weak blocking trees leaves 593 of 12,486 candidate shapes. | Geometric arguments and finite certificates. No claim that the remaining shapes are realizable. |

## Companion publications and formalizations

| Topic | Public material |
| --- | --- |
| Regular polygons | [Pentagon construction](https://github.com/Magicalliuning/convex-body-complete-mixability-bounds/pull/1), [remaining cases](https://github.com/Magicalliuning/convex-body-complete-mixability-bounds/pull/2) and [Lean sources](https://github.com/Magicalliuning/convex-body-complete-mixability-bounds/tree/c78a11b3a7e0f7b791958259a5fac28674249b93/formalization/src/regular-polygons). The exceptional list comes from [Kulhia](https://github.com/jaakkokulhia/mixes-lean/blob/c73d21a893530a7244fbc9627ce8f63fa938827e/Mixes/PolyFinal.lean#L26-L54). |
| Symmetric convex bodies | [Three-column representation, v2](https://github.com/Magicalliuning/symmetric-convex-body-three-copies/blob/c3071549212a9ee2523584cdac8898ade8e05bc0/paper/main.pdf) and [three-copy proof](https://github.com/lefttosolve2/open-math-agents/pull/386539). The newer manuscript extends beyond the formal results. |
| Simplex cone marginal | [One boundary marginal and the remaining volume marginals](https://github.com/Magicalliuning/convex-body-complete-mixability-bounds/tree/c78a11b3a7e0f7b791958259a5fac28674249b93/formalization/src/simplex-cone). |
| Two ququarts | [Birank (6,6) and all rank-three projections on either single side](https://github.com/Magicalliuning/two-ququart-ppt-edge-projections/tree/eacd8e7e508e3fd952e5df154850d5b47eff1f47). |
| Two ququints | [Centered two-direction obstruction](https://github.com/Magicalliuning/two-ququint-stabilizer-entropy-obstruction/pull/1), [Lean proof](https://github.com/Magicalliuning/two-ququint-stabilizer-entropy-obstruction/pull/2) and [partial progress on E28](https://github.com/jpbruneton/open_quantum_problems/issues/230). |
| Shared dice | [Exact five-player value](https://github.com/Magicalliuning/matching-pennies-five-player-exact/blob/main/docs/FivePlayers.md) and [finite verification materials](https://github.com/Magicalliuning/matching-pennies-five-player-exact). The general odd-player equality remains open. |
| Higher powers | [Quintic residual cases and sextic proof](https://github.com/Magicalliuning/higher-power-trinomial-unified-lean/tree/main/w2_d5_rem18_and_d6_20261227). The quintic result retains its congruence restriction. |
| Six bodies, five equal masses | [Selected branches of diagrams 7, 88 and 94](https://github.com/Magicalliuning/planar-six-body-five-equal-masses-finiteness/tree/main/closure_20261227), with the limits of each elimination. |
| Random-cluster connectivity | [Series-parallel Lean proof](https://github.com/Magicalliuning/random-cluster-series-parallel-lean), [general-graph progress](https://github.com/Magicalliuning/random-cluster-series-parallel-positivity/tree/main/r3h3_progress_20261227) and [upstream reduction](https://github.com/lefttosolve2/open-math-agents/pull/349549). |
| Digit shifts and sparse squares | [Short periods](https://github.com/Magicalliuning/a402459-short-periods-paper1), [short orders](https://github.com/Magicalliuning/a402459-short-order-abc), [general bases](https://github.com/Magicalliuning/general-digit-shift-abc), [ternary Padé](https://github.com/Magicalliuning/ternary-pade-a176189) and [Cantor restrictions](https://github.com/Magicalliuning/cantor-wieferich-a176189). |
| Quantum information | [Generalized Pauli counterexample](https://github.com/Magicalliuning/generalized-pauli-channel-norm-counterexample), [two-copy cloning bounds](https://github.com/Magicalliuning/two-copy-quantum-cloning-bounds) and [earlier two-qutrit bounds](https://github.com/Magicalliuning/two-qutrit-appt-extreme-rays). |
| Reductions | [A266191](https://github.com/lefttosolve2/open-math-agents/pull/344571) and [tournamenton trees](https://github.com/lefttosolve2/open-math-agents/pull/348627). These cover reduction steps. |

## Reproduction

Check the source inventory with `sha256sum -c SHA256SUMS` on Linux. For the Lean projects, use a prepared Linux x86-64 environment with Lean 4.33.1 and the [pinned Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and its dependencies on LEAN_PATH. The ternary project also needs the two documented Open Math Agents modules. Use a fresh process for each project.

```sh
python3 replay.py delacorte --kernel
python3 replay.py half-connected
python3 replay.py ternary-squares
python3 replay.py two-qutrits --kernel
```

The [replay script](replay.py) uses an isolated temporary directory. The qutrit project builds native plugins from the included Lean sources using the Lean distribution's clang and ld.lld. Inspect the sources before running code. The option `--check-order` checks dependencies and input paths without running the prover. See each directory for the extent of historical checks and checks repeated for this release.

AI assistants contributed substantially to exploration, proofs, formalization, code, verification and exposition. Separate automated checks do not constitute human peer review. The notes retain links to prior results and data sources. No general priority claim is made. Third-party data remain subject to the terms identified in their respective directories.
