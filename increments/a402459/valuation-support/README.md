# Supporting proofs for the A402459 valuation reduction

Liuning Peng (@Magicalliuning) with OpenAI Codex, 30 December 2026.

The three files are the exact proposed [valuation reduction](https://github.com/lefttosolve2/open-math-agents/pull/408622) and proofs of its first two hypotheses. They use the [merged zero-remainder step](https://github.com/lefttosolve2/open-math-agents/pull/403869). The mathematical development is in [valuation-frontier](../valuation-frontier/). See the [original question](https://oeis.org/A402459) by Himesh Neupane and [R3](https://github.com/lefttosolve2/open-math-agents/pull/344065) by mn4wdrvvbk-concorde.

* H1 is the variable-precision integer Padé bound at coefficient one. It gives the floor inequality used to bound the offset.
* H2 is the bounded Hensel exclusion in the odd leading-one range. The application uses five independent blocks of 2000 consecutive indices. Lean checks the exact root equation and range of each seed before reducing its block. This lowers peak memory relative to the single large check when Mathlib is also loaded.
* H3, the unbounded residual problem with at most one shifted-root candidate per valuation, is open.

All files passed local Lean 4.33.1 checks with the upstream lint and statement guard and axiom inspection. The two step proofs were checked against the exact reduction proposed in PR #408622. As of this release the PR is pending. A local check of a dependent proof does not make the parent available on the live platform. The supplement makes no claim of platform acceptance.

## Replay

Start in an OMA Lean 4.33.1 project where the merged module `OMAReductions.R_oeis_a402459_R3_H1_R1` is built. Run `lake env bash /absolute/path/to/valuation-support/replay.sh`. The script uses a temporary copy of the merged OMAReductions modules so that Lean can find the new module under the same root. It leaves the project unchanged. It prints the axiom reports for the reduction and the two distinct proofs, each of which declares its own OMA.solution.
