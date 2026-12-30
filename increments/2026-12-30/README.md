# Lean research supplements · 30 December 2026

Liuning Peng (@Magicalliuning), with Antigravity and Codex. Original attributions in the sources apply. This collection brings together 524 source files in 15 topics, including 390 generated certificate modules. These counts describe files. They do not measure the number of new results.

## Selected results

- [Seven-player shared dice](shared-dice/SevenEdge5.lean) gives a lower bound of eight live edges under the stated least-counterexample and payment hypotheses. The general eight-edge argument remains open.
- [Random-cluster four-point correlation](random-cluster/HubDumbbellExt.lean) covers graphs with at most six vertices, positive edge weights and 0 < q < 1. The general case remains open.
- [A402459](a402459/UnboundedCoveringM21.lean) eliminates the zero-remainder branch for 2 ≤ m ≤ 21 and every natural v under its digit and arithmetic constraints. This does not settle H1.
- [Two ququints](ququint/P_R1H3R1H1R1_H1.lean) proves the Wigner-moment obstruction for one child of [the proposed reduction](https://github.com/lefttosolve2/open-math-agents/pull/407597).
- [A303462](a303462/ModularDensity.lean) proves a logarithmic growth exponent of one in each fixed arithmetic progression. Surjectivity remains open.
- [Uniform forests](uniform-forests/CentenoTheorem.lean) records the matrix inequality and the hypotheses under which it is used.

## Verification and delivery

[The source manifest](manifest.json) records SHA-256, evidence and publication scope for each file. Checks span author-side Lean builds, selected axiom audits and formal submission checks. There was no fresh build of this entire collection. Use the per-file statements and imports for exact hypotheses. Verification of parts of a conditional argument leaves its premises open.

[Left to Solve batch 408041](https://github.com/lefttosolve2/open-math-agents/pull/408041) contains three step proofs and nine reductions. A submitted file still needs an upstream verdict. The A266191 occurrence criterion in R4.H2.R2 is written as the odd and even cases of the same hypothesis. Extra root reductions for A266191 and extra reductions of A303462 R1.H2 remain supplementary in view of the protocol's limit. Files for unmerged parent reductions are retained here until eligible. The seven order-eight Delacorte certificates are archived alternatives for steps already solved upstream.

## Reading and replay

This is a source supplement to the existing Lean projects. Use Lean 4.33.1 and the corresponding mathlib and OMA imports for the submitted files. The [import index](imports.json) points to earlier packages and upstream prerequisites. Load each topic separately. Keep each OMA proof in its own module, since multiple files define OMA.solution. Map dotted file names in oma/reductions to the corresponding OMAReductions.R_ module names used by the official tools. The generated two-qutrit modules go on the same import path as their wrappers and cover only the ranks and conditional certificates included here.
