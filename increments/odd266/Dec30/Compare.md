# Comparison with the original high-valuation reduction

Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6). December 30, 2026. Apache 2.0.

[Compare.lean](Compare.lean) shows how the two estimates of [#403426](https://github.com/lefttosolve2/open-math-agents/pull/403426) for [A266191](https://oeis.org/A266191) imply the single sufficient binary-length bound in [Track.lean](Track.lean).

For $d\ge3456$, suppose at most $3^d$ odd entries of the first $11^d+3$ terms are at least $2^{2^{\lfloor d/2\rfloor}}$, and every odd part at positions 2 through $11^d+3$ is below $2^{3^d}$. Among odd entries of at least $2^{d-3}$ bits, the count is at most $3^d$ and each has at most $3^d$ bits. Their total bit length is thus at most $9^d$, and $384\cdot9^d\le10^d$. This leaves a factor of two to spare in the sufficient condition from `valuation_supply`. The new budget permits an isolated large odd entry above the old per-term ceiling. We make no assertion that such an entry actually occurs.

Follow [Track.md](Track.md), using `-o Track.olean` in its compilation command. Then run the following in the same directory with Lean 4.33.1 and the same Mathlib environment.

```sh
lake env bash -c 'LEAN_PATH=".:$LEAN_PATH" lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Compare.lean'
```

Check all three axiom reports against `propext`, `Classical.choice` and `Quot.sound`. See [NOTICE](NOTICE) and [LICENSE](LICENSE).
