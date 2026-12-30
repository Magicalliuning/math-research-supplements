# oeis-a074208.R1.H2.R2.H1

Standalone pure-Mathlib Lean 4 proof of `OMA.R_oeis_a074208_R1_H2_R2.H1`: uniform boundedness of the Mersenne prime-factor reciprocal product series.

## Result

With `P j = (Ico 3 j).filter Nat.Prime` and `ρ i = ∑ p ∈ (2 ^ i - 1).primeFactors, (p : ℝ)⁻¹`, there exists `A ≥ 0` such that for all `N : ℕ`:

$$\sum_{j=3}^{N} 2^j \prod_{\substack{3 \le i < j \\ i \text{ prime}}} \rho(i) \le A.$$

## Proof Outline

1. **Mersenne divisor congruence** (`mersenne_prime_dvd_sub_one`): For every odd prime `i ≥ 3` and prime `p ∣ 2 ^ i - 1`, `orderOf (2 : ZMod p) = i` and `p` is odd, so `2 * i ∣ p - 1`.
2. **Dyadic harmonic bound** (`rho_le_log_div`, `rho_pow_eight_le`): Injecting `p ↦ (p - 1) / (2 * i)` into positive integers and bounding the resulting sum by the dyadic harmonic sum yields `ρ i ≤ (Nat.log 2 i + 1) / (2 * i)`, hence `(ρ i) ^ 8 ≤ (i : ℝ)⁻¹ ^ 7` for all primes `i ≥ 2 ^ 33`.
3. **Elementary Chebyshev primorial lower bound** (`cheb_dvd_and_val`, `cheb_step_ge`, `primorial_lower`): For `N m = (30 * m)! * m! / ((15 * m)! * (10 * m)! * (6 * m)!)`, Legendre's formula gives `v_p(N m) ≤ Nat.log p (30 * m)` for every prime `p`, while direct factor bounds give `N (m + 1) ≥ 5 × 10¹¹ * N m` for `m ≥ 100`. Peeling off prime powers with `p ≤ √(30 m)` yields `250_000_000_000 ^ (m - 100) ≤ 2 ^ 100 * ∏_{p ≤ 30 m} p` for all `m ≥ 2 ^ 20`.
4. **Geometric tail bound**: Since `320 ^ 30 ≤ 250_000_000_000 ^ 7`, the 8th power of term `j` is bounded by `K * (4 / 5) ^ j`, so term `j` is bounded by `(K + 1) * (99 / 100) ^ j` for all `j ≥ 30 * 2 ^ 20 + 1`, giving a uniform bound across all `N`.

## Verification

- Lean 4.33.1 + Mathlib, `-DautoImplicit=false`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
- `#print axioms OMA.solution`: `[propext, Classical.choice, Quot.sound]`.
- Passes upstream `tools/lint.py --code` and full catalog lint.

## Credits

- Problem statement: [statements/oeis-a074208.lean](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a074208.lean)
- Reduction `R1.H2.R2`: `@winsid96` ([reductions/oeis-a074208.R1.H2.R2.lean](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a074208.R1.H2.R2.lean))
- Original OEIS entry: https://oeis.org/A074208 (Benoit Cloitre)
