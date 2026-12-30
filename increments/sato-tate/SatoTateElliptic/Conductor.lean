/-
Copyright 2026 Magicalliuning.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import SatoTateElliptic.QuadFormReduction
public import Mathlib.Data.ZMod.Basic

/-!
# Conductor descent for the rational CM list

A local index inequality is enough. Divisibility by the unit count is not
needed. Prime-power tests alone leave one extra possibility at discriminant
−3. Reducing the norm equation modulo 6 excludes it.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SatoTateElliptic.QuadFormReduction

/-- The extra mixed conductor passes every individual prime-power test. -/
theorem six_passes_local_tests :
    ∀ p e : ℕ, p.Prime → 1 ≤ e → p ^ e ∣ 6 → orderIndexPrimePow 3 p e ≤ 3 := by
  intro p e hp he hd
  have hdiv := (dvd_pow_self p (by omega : e ≠ 0)).trans hd
  have hp23 : p = 2 ∨ p = 3 := by
    have h := Nat.le_of_dvd (by decide) hdiv
    interval_cases p <;> first | decide | exact absurd hp (by decide) | exact absurd hdiv (by decide)
  have he1 : e = 1 := by
    by_contra hn
    have hsq := (pow_dvd_pow p (by omega : 2 ≤ e)).trans hd
    rcases hp23 with rfl | rfl <;> exact absurd hsq (by decide)
  subst e
  rcases hp23 with rfl | rfl <;> decide

/-- A scalar unit times an Eisenstein unit has imaginary coefficient
zero or a unit. This fails for (1,2), whose norm is 7. -/
theorem mod_six_obstruction :
    ¬ (∀ x y : ZMod 6, IsUnit (x ^ 2 + x * y + y ^ 2) → y = 0 ∨ IsUnit y) := by
  intro h
  have hnorm : (1 : ZMod 6) ^ 2 + 1 * 2 + 2 ^ 2 = 1 := by decide
  rcases h 1 2 (by rw [hnorm]; exact isUnit_one) with hz | hu
  · exact absurd hz (by decide)
  · have he : (2 : ZMod 6) * 3 = 0 := by decide
    exact absurd (hu.mul_left_cancel (he.trans (mul_zero _).symm)) (by decide)

/-- Collapse the local bounds to one prime divisor of exponent one. -/
private theorem local_options {D p e : ℕ} (hD : D ∈ heegnerAbs)
    (hp : p.Prime) (he : 1 ≤ e)
    (hle : orderIndexPrimePow D p e ≤ (if D = 3 then 3 else if D = 4 then 2 else 1)) :
    e = 1 ∧ ((D = 3 ∧ (p = 2 ∨ p = 3)) ∨ ((D = 4 ∨ D = 7) ∧ p = 2)) := by
  have h3 : p ^ (e - 1) * (p - 1) ≤ 3 :=
    (orderIndexPrimePow_ge D p e hp he).trans (hle.trans (by split_ifs <;> decide))
  have hp4 : p ≤ 4 := by
    have h := Nat.one_le_pow (e - 1) p hp.pos
    have : p - 1 ≤ 3 := by nlinarith
    omega
  have hp23 : p = 2 ∨ p = 3 := by
    have := hp.two_le
    interval_cases p
    · left; rfl
    · right; rfl
    · exact absurd hp (by decide)
  have he2 : e ≤ 2 := by
    by_contra h
    have hh := Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ e - 1)
    rcases hp23 with rfl | rfl <;> omega
  simp only [heegnerAbs, Finset.mem_insert, Finset.mem_singleton] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hp23 with rfl | rfl <;> interval_cases e <;>
    first | decide | exact absurd hle (by decide)

/-- For an allowed field discriminant, local index bounds and the unit
covering property at 6 imply that the order belongs to the list of thirteen. -/
theorem cm13_of_local_bounds {D f : ℕ} (hD : D ∈ heegnerAbs) (_hf : 1 ≤ f)
    (hloc : ∀ p e : ℕ, p.Prime → 1 ≤ e → p ^ e ∣ f →
      orderIndexPrimePow D p e ≤ (if D = 3 then 3 else if D = 4 then 2 else 1))
    (hcover : D = 3 → 6 ∣ f →
      ∀ x y : ZMod 6, IsUnit (x ^ 2 + x * y + y ^ 2) → y = 0 ∨ IsUnit y) :
    f ^ 2 * D ∈ cm13Abs := by
  by_cases h1 : f = 1
  · subst f
    simp only [heegnerAbs, Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨p, hp, n, rfl⟩ := Nat.exists_prime_and_dvd h1
  have hopt (q : ℕ) (hq : q.Prime) (hd : q ∣ p * n) :=
    (local_options hD hq le_rfl (hloc q 1 hq le_rfl (by simpa using hd))).2
  have hpo := hopt p hp (dvd_mul_right _ _)
  have hn1 : n = 1 := by
    by_contra hn
    obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd hn
    have hqo := hopt q hq (dvd_mul_of_dvd_right hd p)
    have hprod : p * q ∣ p * n := mul_dvd_mul_left p hd
    by_cases he : p = q
    · subst q
      have hs := local_options hD hp (by decide : 1 ≤ 2)
        (hloc p 2 hp (by decide) (by rwa [sq]))
      exact absurd hs.1 (by decide)
    · have h3 : D = 3 := by omega
      have h6 : p * q = 6 := by
        rcases hpo with ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩ <;> omega
      exact mod_six_obstruction (hcover h3 (h6 ▸ hprod))
  rw [hn1, mul_one]
  rcases hpo with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩ <;> decide

end SatoTateElliptic.QuadFormReduction
