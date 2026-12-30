import UnifiedBounds

/-!
# Sanity checks and concrete specializations for `effective-abc-unified`
-/

namespace EffectiveA402459

open EffectiveABC

/-- Check `natRadical` on small primes and prime powers. -/
example : natRadical 1 = 1 := natRadical_one
example : natRadical 2 = 2 := natRadical_prime Nat.prime_two
example : natRadical 3 = 3 := natRadical_prime Nat.prime_three
example : natRadical 27 ≤ 3 := by
  rw [show (27 : ℕ) = 3 ^ 3 by decide]
  exact (natRadical_pow_le 3).trans_eq (natRadical_prime Nat.prime_three)

/-- Check `core_two_sq_pow3_rad` exact tightness on `(g, u, B, Q, i, r) = (3, 3, 6, 2, 1, 1)`. -/
example :
    3 ^ (2 * 1) * natRadical (6 * 2 * 6) ^ 2 ≤ 216 * 6 ^ 3 := by
  exact core_two_sq_pow3_rad (g := 3) (u := 3) (B := 6) (Q := 2) (i := 1) (r := 1)
    (x := 6) (y := 2) (z := 6) (M := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) le_rfl le_rfl

/-- Check `r3h1_high_val_tower` explicit threshold at `m = 1`: `4 * v ≥ 3 * (n + 1)`
forces `5 * 3^(2 * n) < 18^6 * (towerK 3)^10`. -/
theorem r3h1_high_val_m1 (ht : AbcQTower) {n u c b y v : ℕ}
    (hu_pos : 0 < u) (h4u : 4 * u < 3 ^ n)
    (heq : u ^ 2 = b + 3 ^ n * c)
    (hy_eq : 2 * y ^ 2 + 1 = 5 * (3 ^ n) ^ 2 + 2 * (b + 3 ^ n * (2 * u + c)))
    (hvu : 3 ^ v ∣ u) (hvn : v ≤ n)
    (hv_ge : 3 * (n + 1) ≤ 4 * v) :
    5 * 3 ^ (2 * n) < 18 ^ 6 * (towerK 3) ^ 10 := by
  have h := r3h1_high_val_tower ht (m := 1) hu_pos h4u heq hy_eq hvu hvn hv_ge
  rw [show 3 * 1 + 3 = 6 by decide, show 2 * 1 + 1 = 3 by decide,
    show 6 * 1 + 4 = 10 by decide] at h
  exact h

/-- Check `r3h2_valuation_tower` explicit threshold at `m = 1`: `8 * v ≥ 3 * (n + 1)`
forces `3^n ≤ 18^6 * (towerK 3)^10`. -/
theorem r3h2_valuation_m1 (ht : AbcQTower) {n u x v : ℕ}
    (hu : 0 < u) (hu2_lt : u ^ 2 < 3 ^ n) (hu2_ge : 3 ^ n ≤ 2 * u ^ 2 + 1)
    (hx_eq : 2 * x ^ 2 + 4 * u * 3 ^ n = (3 ^ n) ^ 2 + 2 * u ^ 2 + 1)
    (hxv : 3 ^ v ∣ x) (h2vn : 2 * v ≤ n)
    (hv_ge : 3 * (n + 1) ≤ 8 * v) :
    3 ^ n ≤ 18 ^ 6 * (towerK 3) ^ 10 := by
  have h := r3h2_valuation_tower ht (m := 1) hu hu2_lt hu2_ge hx_eq hxv h2vn hv_ge
  rw [show 3 * 1 + 3 = 6 by decide, show 2 * 1 + 1 = 3 by decide,
    show 6 * 1 + 4 = 10 by decide] at h
  exact h

/-- Check `r3h2_const_block_tower` explicit threshold at `m = 1`: any constant block of
width `r ≥ 3 * (n + 1) / 4` in `3^n - 1 - u^2` forces `3^r ≤ 4 * 216^6 * (towerK 3)^10`. -/
theorem r3h2_const_block_m1 (ht : AbcQTower) {n u i r δ : ℕ}
    (hu : 0 < u) (hu2_lt : u ^ 2 < 3 ^ n) (hu2_ge : 3 ^ n ≤ 2 * u ^ 2 + 1)
    (hb_dig : ∀ j : ℕ, (3 ^ n - 1 - u ^ 2) / 3 ^ j % 3 ≤ 1)
    (hir : i + r ≤ n) (hδ : δ ≤ 1)
    (hconst : ∀ j, i ≤ j → j < i + r → (3 ^ n - 1 - u ^ 2) / 3 ^ j % 3 = δ)
    (hr_ge : 3 * (n + 1) ≤ 4 * r) :
    3 ^ r ≤ 4 * 216 ^ 6 * (towerK 3) ^ 10 := by
  have h := r3h2_const_block_tower ht (m := 1) hu hu2_lt hu2_ge hb_dig hir hδ hconst (by omega)
  rw [show 3 * 1 + 3 = 6 by decide, show 2 * 1 + 1 = 3 by decide,
    show 6 * 1 + 4 = 10 by decide] at h
  exact h

end EffectiveA402459
