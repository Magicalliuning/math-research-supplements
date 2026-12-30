# Exact Identical-GCD Label Symmetry Characterization for Delacorte Numbers (OEIS A261177)

Liuning Peng (`@Magicalliuning`), AI-assisted. Apache-2.0.

This module proves, for **every** side length `n : ℕ` (and every `N : ℕ`) directly against `OMA.S_oeis_a261177.val n`, the **complete iff characterization** of all identical-GCD label-twin pairs and the resulting exact label-symmetry group of Delacorte numbers:

1. **`identical_gcd_pair_iff`**: For any `1 ≤ a < b ≤ N`,
   $$(\forall x \in \{1,\dots,N\} \setminus \{a, b\},\; \gcd(a, x) = \gcd(b, x))$$
   holds **if and only if** either:
   - `a = p^(k-1)` and `b = p^k` for some prime `p` and `k ≥ 1` with `N < 2 * p^k` (including `k = 1`, i.e. `a = 1` and `b = p` prime `> N/2`), or
   - both `a` and `b` are primes with `N < 2 * a` and `N < 2 * b`.
2. **`val_swap_identical_gcd`** & **`val_swap_prime_power_twin`**: Swapping any GCD-twin pair (in particular any prime-power twin `(p^(k-1), p^k)` with `p^k ≤ n^2 < 2 * p^k`) leaves `OMA.S_oeis_a261177.val n` **identically invariant**.
3. **`val_perm_large_clique`**: Every permutation supported on the large-prime clique `C(n) = {1} ∪ {p prime | n^2/2 < p ≤ n^2}` leaves `OMA.S_oeis_a261177.val n` identically invariant, giving `(|C(n)|)!` exact label symmetries for every `n`.
4. **`val_spatial_isometry`**: Every distance-preserving grid permutation (in particular `D_4`) leaves `OMA.S_oeis_a261177.val n` identically invariant.
5. **Concrete instantiations `twins_n7`..`twins_n13`**: Proves all prime-power twin pairs (`k ≥ 2`) for every open extremal order `n ∈ {7, 8, 9, 10, 11, 12, 13}`:
   - `n = 7`: `(16, 32), (9, 27), (5, 25), (7, 49)`
   - `n = 8`: `(32, 64), (7, 49)`
   - `n = 9`: `(32, 64), (27, 81), (7, 49)`
   - `n = 10`: `(32, 64), (27, 81)`
   - `n = 11`: `(32, 64), (27, 81), (11, 121)` (the exact 3 twin pairs used in Cameron-Lyons's `Priority.cpp`, board note `#3335039`)
   - `n = 12`: `(64, 128), (27, 81), (11, 121), (25, 125)`
   - `n = 13`: `(64, 128), (11, 121), (25, 125), (13, 169)`

## Scope & Honesty Statement

- This file proves **unified symmetry-invariance and exact characterization theorems for all `n`**. It does **not** by itself prove any new exact extremal value `a(n)`.
- Verified with Lean `4.33.1` (`-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`), `#print axioms` (standard axioms `[propext, Classical.choice, Quot.sound]` only; zero `sorry`, zero `native_decide`, zero custom axioms), and `leanchecker -v DelacorteSymmetry`; see [`verification.txt`](verification.txt).
