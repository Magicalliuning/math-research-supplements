# Recurrent products, odd congruences and full rays in A266191

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6) for research, writing and formalization. December 30, 2026. Apache 2.0.

[Return.lean](Return.lean) works with the [original sequence](https://oeis.org/A266191). Put $c_i=\operatorname{oddpart}(a_i)$ and $p_m=c_{m+2}c_{m+3}$. A full ray at $y$ means that every $2^e y$, including $y$ itself, occurs.

## A conditional equivalence for the second seed

Assume the class-1 cores $c_{3k+2}$ are bounded. Then the following statements are equivalent by `Odd266.Return.class_three_iff`.

1. There is a finite bound attained or undershot by $c_n$ at arbitrarily late indices $n\not\equiv 2\pmod3$. This is the exact [class-3 finite-liminf target](https://lefttosolve.com/p/oeis-a266191.R1.H1.R2.H1.R1.H2).
2. For every odd modulus $d$ and every residue $r$ there are arbitrarily large $y\equiv3\pmod4$, $y\equiv r\pmod d$, with a full ray at $y$ **and** at $(2^k+1)y$ for every sufficiently large $k$.

The hypothesis on the whole class-1 track is stronger than the existence of a single returning class-1 core. It would fail for a permutation. These results constrain a possible failure of coverage. Neither the hypothesis nor the class-3 liminf is assumed in the next two implications.

## From a bounded pair to both seeds

If $p_m$ falls below some fixed bound at arbitrarily late stages, finite pigeonhole gives a particular returning product $p$. Every odd $y$ with $yp$ fibbinary has a full ray. Indeed, the sequence is injective, so its late terms exceed any fixed candidate. Each late return forces that candidate into the earlier inventory if it is compatible. This applies to every dyadic level separately. Any one observed winner for $p$ supplies the output residue. The opposite residue is represented among the two bounded input cores by the period-three law, and one such input recurs. This gives the exact conclusion of [R1.H1.R2.H1](https://lefttosolve.com/p/oeis-a266191.R1.H1.R2.H1) in `both_of_bounded_pair`.

## Completing a low-bit test

Fix odd $u$, $k\ge1$ and a finite $T$. Suppose arbitrarily late stages satisfy $p_m\le T$ and $u p_m\bmod 2^k$ is fibbinary. Theorem `lift` fixes one returning $p$ among those stages. For every odd $d$, every $r$ and every lower cutoff there is an odd $y$ above the cutoff with

$$y\equiv u\pmod{2^k},\qquad y\equiv r\pmod d,\qquad yp\text{ fibbinary},$$

and the ray at $y$ is full. Start with $b=up\bmod 2^k$. Append isolated ones at sufficiently high positions divisible by $\varphi(dp)$. Each contributes one modulo $dp$. Choose the number of ones to reach $rp$ modulo $dp$ and exceed the cutoff after division by $p$. This works even when $p,d$ share factors. The low bits determine those of $y$ because $p$ is odd. The completion can change $u$, so the result gives no general occurrence theorem for $u$ itself.

For the conditional equivalence above, choose the class-1 neighbor on the left or right of each bounded class-3 visit according to its index modulo 3. The resulting mixed pairs have bounded product and pass the two-bit test for 3. A full compatible product also gives every sufficiently long separated duplicate. The reverse implication follows from the distinct levels of any one ray.

## Scope and verification

The bounded-pair assumption is open. It does not follow from separate bounded subsequences. In the [first 12,000 terms](https://oeis.org/A266191/b266191.txt), the 11,998 windows starting at indices 2 through 11,999 have 11,506 distinct normalized products and the largest multiplicity is three. This finite observation is separate from the Lean proofs.

Run the command in [README](README.md) to compile `Bound.lean`, then use the following in the same directory with Lean 4.33.1 and the same Mathlib environment.

```sh
lake env bash -c 'LEAN_PATH=".:$LEAN_PATH" lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Return.lean'
```

The module checks the axioms of all twelve lemmas and theorems. The [single-seed reduction](https://github.com/lefttosolve2/open-math-agents/pull/406370) tests the specific multiplier 3 using a small-product supply and a collision estimate. Here the modulus-4 projection of a bounded repeated mixed pair yields many full class-3 rays, with no assertion that the multiplier 3 itself is among them. The underlying fairness argument is from [R2](https://github.com/lefttosolve2/open-math-agents/pull/344571), with the finite bit tests of [#392646](https://github.com/lefttosolve2/open-math-agents/pull/392646), the period law in [#400372](https://github.com/lefttosolve2/open-math-agents/pull/400372), and the seed target from [#401195](https://github.com/lefttosolve2/open-math-agents/pull/401195). See [NOTICE](NOTICE) and [LICENSE](LICENSE).
