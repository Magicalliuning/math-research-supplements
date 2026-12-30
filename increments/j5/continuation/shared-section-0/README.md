# Symbolic identification of the first projection section

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the mathematics, Lean implementation and verification. The projection setup is from [a22886, Section 4](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex). The sparse table and symbolic builder are from the earlier AGY-assisted [source supplement](../../../2026-12-30/two-qutrits).

[SharedSection0.lean](SharedSection0.lean) proves `Qutrit.PrefixShared.section0` for every natural rank parameter K. The first stored section of the rank-one table equals the result obtained by constructing the projection polynomials, polarizing, and collecting their sparse coefficients for (K,10,3,16200) in section 0. The proof performs the full integer identity at K = 1 and uses [rank independence](../rank-invariance/README.md) to obtain all K.

The 48 rows cover the upper triangles of a block of size six and nine blocks of size two. The separately verified [stored equalities](../stored-six/README.md) identify this section across all six ranks. The remaining sections, the transition from polynomial data to the physical forms, and the positivity checks require separate arguments. This identifies coefficients and does not establish the parent conjecture.

Run `bash replay.sh` in this directory from a full repository checkout with Lean 4.33.1 and leanchecker in PATH. The exact symbolic reduction can be slow. No Mathlib imports or external numerical solvers are used. [Source hashes](sources.sha256) and [author checks](verification.txt) are included.
