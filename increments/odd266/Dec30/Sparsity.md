# Fixed-multiplier sparsity and the residue obstruction

Liuning Peng (@Magicalliuning). The original arguments and draft were developed with Antigravity. The proof adaptation, checking and exposition were assisted by OpenAI Codex (GPT-6). December 30, 2026. Apache 2.0.

For [A266191](https://oeis.org/A266191), let $F$ mean that the binary expansion has no adjacent ones. Fix a positive multiplier $t$. For every prefix length $N$ and every $M\ge1$, [Sparsity.lean](Sparsity.lean) gives

$$\#\{1\le n\le N:t a_n\le M,\ F(t a_n)\}^{10}\le 2^{59}M^7.$$

The braces count input indices, with the threshold on the entire product. Below the strict threshold $2^r$ the count is at most $F_{r+2}-1$, with $F_j$ the Fibonacci numbers indexed from $F_0=0$. This follows by injectivity, exclusion of zero and the [earlier exact word count](https://github.com/Magicalliuning/math-research-supplements/blob/2df6d199303c41ca83cfacdd235ed31b952c8c67/increments/2026-12-30/a266191/UnconditionalFibbinaryCosetsAndMod16Obstruction.lean). An elementary eight-step induction gives $F_{n+8}\le48 F_n$ for $n\ge3$, and $48^{10}\le 2^{56}$ yields the exponent $7/10$.

The module also proves the exclusions implied by the [period-three law](https://github.com/lefttosolve2/open-math-agents/pull/344571). At indices $n\ge2$ with $n\not\equiv2\pmod3$, $F(a_n)$ fails. At $n=1$ and $n\equiv2\pmod3$, $F(3a_n)$ fails. The proof includes the corresponding prefix counts. For fixed $t$ the upper bound alone says nothing about infinitely many hits. It does not apply directly to a varying product of adjacent terms.

## Reproduction

Use Lean 4.33.1 with Mathlib and first compile [Bound.lean](Bound.lean) as in [README](README.md). Then run in the same directory.

```sh
lake env bash -c 'LEAN_PATH=".:$LEAN_PATH" lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Sparsity.lean'
```

Check the ten axiom reports, including the previously proved word count. The three permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. [NOTICE](NOTICE) and [LICENSE](LICENSE) give attribution and licensing terms.
