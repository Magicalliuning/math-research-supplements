# Unified `∀ n` Divisor-Variance Identity, Radial-Weight Monotonicity, and Dual-Certificate Soundness for Delacorte Numbers (OEIS A261177)

Liuning Peng (`@Magicalliuning`), AI-assisted. Apache-2.0.

This module proves, uniformly for **every** side length `n : ℕ` directly against `OMA.S_oeis_a261177.val n`, four foundational theorems unifying the analytic and LP-dual theory of Delacorte numbers:

1. **`four_val_eq_radial_sub_centroid`**: For every `n : ℕ` and every bijection `q : Fin (n*n) ≃ Fin n × Fin n`,
   $$4 \cdot \mathrm{val}(n, q) = \sum_{i} W(n^2, i+1)\, r_n^2(q(i)) - \sum_{d=1}^{\lfloor n^2/2 \rfloor} \varphi(d) \left(\left(\sum_{d \mid i+1} c_x(q(i))\right)^2 + \left(\sum_{d \mid i+1} c_y(q(i))\right)^2\right)$$
   where $W(N, m) = \sum_{d \in [1, N/2], \, d \mid m} \varphi(d) \lfloor N/d \rfloor$ and $c_x(s) = 2 s_1 - (n-1)$, $c_y(s) = 2 s_2 - (n-1)$.
2. **`four_val_le_radial`** & **`four_val_eq_radial_iff`**: Universal radial energy upper bound `4 * val n ≤ radial(q)` for all `n`, with **exact equality if and only if** every divisor class `d ∈ [1, ⌊n^2/2⌋]` has zero 2D centroid.
3. **`W_mono_of_dvd`**, **`W_min_bound`**, **`W_large_prime_eq_one`**, and **`W_eq_of_dvd_iff_prime_power_twin`**: Complete divisibility monotonicity of radial weights `W(N, m)`, proving that for `1 ≤ a < b ≤ N` with `a ∣ b`,
   $$W(N, a) = W(N, b) \iff \exists p \text{ prime},\; \exists k \ge 1,\; N < 2 p^k \wedge a = p^{k-1} \wedge b = p^k,$$
   matching the exact prime-power twin characterization in [`../gcd-symmetry`](../gcd-symmetry).
4. **`val_le_of_dual_certificate`**: Universal `∀ n` integer dual-certificate soundness theorem (`4 * sc * val n ≤ ∑ u + ∑ v + ∑ M`) subsuming Stage-1 separable axis bands, Stage-2 coupled 2D bands, and arbitrary `k`-free exact divisor-band relaxations for every side length `n`.

## Scope & Honesty Statement

- This module proves **general structural and dual-soundness theorems for all `n : ℕ`**. It does **not** by itself prove any new numerical value `a(n)`.
- Verified with Lean `4.33.1` (`-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`), `#print axioms` (`[propext, Classical.choice, Quot.sound]` only; zero `sorry`, zero `native_decide`, zero custom axioms), and `leanchecker -v DelacorteUnified`; see [`verification.txt`](verification.txt).
