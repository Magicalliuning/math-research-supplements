# When a moment obstruction disproves the cubic benchmark

Liuning Peng · [ORCID](https://orcid.org/0009-0004-2819-1782) · 30 December 2026

The [exact game](https://arxiv.org/abs/2608.00930v1) admits a test with **one explicit polynomial per degree** and no roots to optimize. It also admits an equivalent all-degree test based on quadratures with an explicit tolerance. A violation beyond that tolerance at any one degree disproves the proposed upper bound. This resolves an ambiguity left by failure of an [unrelaxed scalar certificate](../duality), which alone need not indicate any physical improvement.

For any $s>2$ set $w=(4+s)/16$. For any [physical endpoint pair](../physical/Schur.lean) the finite positive measure $\mu$ is the spectral law of $Vv$ against the signed mixed block and $b=s-\langle v,Ev\rangle$. Both come from the same responses and the same unit endpoint vector. Write $G_s(\mu)=\int (s-x)^{-1}\,d\mu(x)$.

Fix $k\ge1$, put $A=T_{k+1}(s/2)>1$, and define
$$
 P_{s,k}(x)=\frac{A-T_{k+1}(x/2)}{s-x},\qquad
 c_{s,k}=\frac{A+1}{A-1},\qquad
 e_{s,k}=\frac{s+2}{8(A-1)}.
$$
The apparent pole cancels. The polynomial has degree at most $k$. Two tests at this degree are

* **Pass** requires $\int P_{s,k}\,d\mu\le(A+1)b$ for every physical pair.
* **Allow** requires $G_s(\nu)\le c_{s,k} b$ for every physical pair and every finitely supported nonnegative law $\nu$ on $[-2,2]$ having the same moments as $\mu$ from 0 through $k$.

The implication chain is
$$
\omega_2\le w\quad \Longrightarrow\quad
\mathrm{Pass}_k\quad \Longrightarrow\quad
\mathrm{Allow}_k\quad \Longrightarrow\quad
\omega_2\le w + e_{s,k}.
$$

Requiring either test for every positive degree is equivalent to $\omega_2\le w$. At the cubic root $s^3-2s^2-17s+2=0$, it is equivalent to **equality** by the achieved three-cycle lower bound. No sign for the entire physical family is asserted. The following are error allowances for tests, conditional on passing, with $5.197\le s\le5.198$.

| Degree | Upper bound on $e_{s,k}$ |
| ---: | ---: |
| 6 | $0.000024$ |
| 10 | $0.000000038$ |
| 16 | $2.4\times 10^{-12}$ |
| 18 | $10^{-13}$ |

## Proof

Pointwise, $(A-1)/(s-x)\le P_{s,k}(x)\le(A+1)/(s-x)$. Integrating and using moment matching proves the first two implications. For the third take $\nu=\mu$. The pointwise inequality
$$
\frac{A+1}{s+16 e_{s,k}-x}\le\frac{A-1}{s-x}
$$
uses $s-x\le s+2$. Raising the physical threshold by $16e_{s,k}$ increases the budget by that same amount and leaves the spectral law unchanged. Now apply the exact [physical Schur equivalence](../physical/Schur.lean). The all-degree converse also follows directly from unbounded growth of $A$.

The factor $c_{s,k}$ is optimal as a **uniform pointwise relative factor**. Among all real polynomials $p$ of degree at most $k$ satisfying $1\le (s-x)p(x)\le c$ on the whole interval, the smallest feasible $c$ is $c_{s,k}$, attained by $P_{s,k}/(A-1)$. For $b'>c$ and $b'>1$, apply the [Chebyshev extremal inequality](https://github.com/leanprover-community/mathlib4/blob/v4.33.1/Mathlib/Analysis/SpecialFunctions/Trigonometric/Chebyshev/Extremal.lean) at $s/2$ to
$$
\frac{b'+1-2(s-2y)p(2y)}{b'-1}.
$$
Its absolute value on $[-1,1]$ is at most one. This gives $(b'+1)/(b'-1)\le A$ and proves sharpness. Physical measures can satisfy additional constraints, so the optimality statement does not imply sharpness of the game error allowance.

The approximation tool is classical. Compare also our [Krylov construction](../krylov.md) for restricting mixed trials. Here the quantified inequalities involve the literal finite game and the same-moment comparison. The earlier [degree-two and degree-three obstructions](../witness_k3) concern zero tolerance.

Run `lake env bash /absolute/path/to/envelopes/replay.sh` from a built Mathlib v4.33.1 workspace. [Response.lean](Response.lean) treats the extremal polynomial, [Hierarchy.lean](Hierarchy.lean) the physical equivalences, [Finite.lean](Finite.lean) the quantitative implications, and [Rates.lean](Rates.lean) the rational rates. [Audit.lean](Audit.lean) prints the axiom dependencies. OpenAI Codex assisted with discovery, proof development and exposition.
