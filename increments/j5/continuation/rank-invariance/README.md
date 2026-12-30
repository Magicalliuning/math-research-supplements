# Rank independence before projection-table evaluation

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the proof, implementation and checks. The mathematical setup is the fixed and pure projection calculation in [a22886, Section 4](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex). The [symbolic polynomial builder](../../../2026-12-30/two-qutrits/PrefixesPoly.lean) comes from the preceding AGY-assisted Lean work.

## Scope

[StoredSix](../stored-six/StoredSix.lean) compared the six finite tables. [PrefixRankInvariant.lean](PrefixRankInvariant.lean) proves a statement about the symbolic construction for **any** natural numbers K and K′, with unrestricted integers M, B and L. In each of sections 0 through 3 the full output of `prefixSectionEntriesPure` is independent of the rank parameter.

The rank enters Y only through a scalar multiple of the symbolic trace of C. The four checks cover the individual generators and every pair used for polarization, including repeated items. The vanishing trace removes the rank term before evaluating the 74 polynomial forms. See `expand_irrel`, `values_irrel`, `group_irrel` and `section_irrel`.

This allows the six-rank symbolic identification to be organized as four shared section comparisons and six rank-dependent ones, with the direct stored equalities providing the transfer. The theorem does not assert those remaining numerical identities, block positivity or the full conjecture.

## Replay

Use the full repository and Lean 4.33.1 with leanchecker in PATH. Run `bash replay.sh` here. No Mathlib modules or external numerical solvers are needed. The [source list](sources.sha256) fixes the four-module dependency closure including this module. The [author verification](verification.txt) lists the successful module checks and axiom reports.
