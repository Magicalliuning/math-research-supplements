# A266191 high-valuation reduction

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6) for research, writing and formalization. Apache 2.0, December 30, 2026.

[Lean source](oeis-a266191.R1.H1.R1.H1.R1.H2.R3.lean) for [the valuation step](https://lefttosolve.com/p/oeis-a266191.R1.H1.R1.H1.R1.H2) of [#400372](https://github.com/lefttosolve2/open-math-agents/pull/400372). This file proves a conditional implication. Both estimates below remain open.

Write $b(x)=1+\lfloor\log_2 x\rfloor$. In the first $11^d+3$ entries count each actual odd value once. The proof uses the following two estimates for all sufficiently large $d$.

1. The number with $2^{d-3}\le b(x)\le 2^d$, multiplied by 384, is at most $5^d$.
2. The sum of $b(x)$ over those with $b(x)>2^d$, multiplied by 384, is at most $10^d$.

Together they bound the total length of odd entries with at least $2^{d-3}$ bits by $10^d/192$. The unconditional lemma `level_bound` then shows that at most $10^d$ positions from 2 through $11^d+3$ have valuation at least $2^d$. See [the finite charging argument](Track.md) and [comparison with #403426](Compare.md). Unlike [#404225](https://github.com/lefttosolve2/open-math-agents/pull/404225), the conditions need no sum over repeated visits.

## Reproduction

Use [open-math-agents](https://github.com/lefttosolve2/open-math-agents/tree/954a583f123afa57a31a5d59a256bbbabb51d996) with the corresponding Mathlib environment and Lean 4.33.1. Place the source in `reductions/` and run

```sh
tools/oma.sh check oeis-a266191.R1.H1.R1.H1.R1.H2.R3
```

Author checks used the upstream Python lint and Lean statement guard against the literal high-valuation target. For the local clean build the root conjecture placeholder was omitted and its literal type used in its first reduction. No statement of the sequence or the valuation target was changed. The checked declarations are `level_bound` and `main` in `OMA.R_oeis_a266191_R1_H1_R1_H1_R1_H2_R3`. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Author checks do not determine the platform's verdict.

The proof uses earlier arguments from [#392646](https://github.com/lefttosolve2/open-math-agents/pull/392646), [#344571](https://github.com/lefttosolve2/open-math-agents/pull/344571) and the [class-growth work](https://github.com/Magicalliuning/math-research-supplements/blob/c94edcf723c5d7693dc05e154994e577c213bad5/increments/odd266/ClassGrowth.lean). See [NOTICE](NOTICE) and [LICENSE](LICENSE).
