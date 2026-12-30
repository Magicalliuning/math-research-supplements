# A301743 · Two hypotheses from Cesàro growth and minimal representatives

Liuning Peng (@Magicalliuning), with Antigravity. The corrections and clean replay were assisted by OpenAI Codex (GPT-6), 30 December 2026. Apache-2.0. See [LICENSE](../LICENSE) and [NOTICE](../NOTICE). The [original conjecture](https://oeis.org/A301743) by Eric Angelini and Jean-Marc Falcoz remains open.

The two assumptions are a bound by C M² on the sum of the first M terms along an unbounded subsequence, and a vanishing proportion of zero-ending minimal representatives among distinct post-seed prefixes. A positive prefix x with d+1 decimal digits is minimal if no smaller member of the same dictionary agrees modulo 10ᵈ. The count uses all prefixes below 10ⁿ and includes zero in the denominator. Both assumptions remain open on the actual sequence.

The Markov estimate first bounds 10ᵏ by 10 times the previous decimal power, hence by 20 C M. The revised proof explicitly multiplies the previous power bound by ten. The resulting lower prefix density supplies the branching estimates. The earlier [density modules](../../2026-12-30/a301743) give the background.

## Exact applications

* [Least missing value above one](R_oeis_a301743_R1_H2_R1_H2_R6.lean) targets the original [insertion step](https://lefttosolve.com/p/oeis-a301743.R1.H2.R1.H2), preserving its initial history and the existence of an infinite valid extension. The guarded cut follows [PR 400065](https://github.com/lefttosolve2/open-math-agents/pull/400065), adapting [@bjquinn's PR 385781](https://github.com/lefttosolve2/open-math-agents/pull/385781) after @brennanmceachran and @qxy2003.

* [Second-nonzero suffix](R_oeis_a301743_R1_H2_R2_H2_R5.lean) applies the same estimates to the finite queue law in [PR 385781](https://github.com/lefttosolve2/open-math-agents/pull/385781) and the [suffix step](https://lefttosolve.com/p/oeis-a301743.R1.H2.R2.H2). The proof uses a direct kernel check of injectivity on the twelve seed values and the queue freshness condition for later terms.

## Status and replay

The historical R numbers name standalone variants. They are not platform verdicts. Both parent targets already have at least three reductions, the limit in the current [submission instructions](https://lefttosolve.com/join.txt). No further submission was made to those targets. Related positive-density versions are [PR 407521](https://github.com/lefttosolve2/open-math-agents/pull/407521) and [PR 407523](https://github.com/lefttosolve2/open-math-agents/pull/407523).

From a Lean 4.33.1 Mathlib environment use `lake env bash /path/to/cesaro-applications/replay.sh`. It builds each listed module into a fresh directory. Only propext, Classical.choice and Quot.sound occur in the public theorem audits.
