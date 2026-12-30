# Standalone proofs of the two valuation estimates

Liuning Peng (@Magicalliuning), 30 December 2026. OpenAI Codex assisted with the proofs, implementation and verification.

These are the H1 proofs for the two parity reductions in [batch #409118](https://github.com/lefttosolve2/open-math-agents/pull/409118), based on merged [#407195](https://github.com/lefttosolve2/open-math-agents/pull/407195). The file ending in `H1.R1.H1.lean` concerns odd lengths. The other concerns even lengths. The [question](https://oeis.org/A402459) is by Himesh Neupane.

They incorporate the [Hensel certificate](../hensel-collapse-10000/), [near-diagonal Hensel estimates](../hensel-band-collapse/), [Padé bound](../valuation-frontier/), [spacing argument](../precision-intervals/) and [nineteen sparse checks](../sparse-checkpoints/) needed for the first hypothesis. The [parent files and combined mathematical statement](../parity-suffixes/) describe the reduction. The two remaining hypotheses in each parity are open.

Both sources passed local checks against the corresponding proposed parents, including the upstream lint, statement guard and axiom reports. The checks used Lean 4.33.1 with one worker and asynchronous elaboration disabled. The default asynchronous mode exceeded the local memory allowance on an attempted combined build. The two files share the argument and differ in their parent import, target and final parity specialization.

Keep the adjacent `parity-suffixes` directory. Run `lake env bash /absolute/path/to/parity-support/replay.sh` in a Lean 4.33.1 OMA environment with `OMAReductions.R_oeis_a402459_R2_H1_R1_H2_R1` built. These are author-side proofs. At publication the reductions are awaiting the platform verdict. Dependent proofs require the corresponding parent on upstream main before separate submission.
