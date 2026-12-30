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
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Plate
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Tactic.ComputeDegree

/-!
# Extracting the fundamental discriminant from a maximal quadratic order

The last theorem takes just the forward implication of the classification
in CN1.classNumber_eq_one_iff (tenth-discriminant authors). No analytic
continuation or estimate for a theta series is used in the conversion.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SatoTateElliptic.F387

open OAI.NumberTheory.BirchSwinnertonDyer.BSD
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
open IntermediateField NumberField Polynomial

variable [Plate]

/-- Divisibility read off from the imaginary coefficient of any integral element. -/
private theorem integral_coeff {x : Qa} (hx : x ∈ gField) (hi : IsIntegral ℤ x)
    (n : ℕ) (a : ℤ) (he : (n : Qa) * x = 2 * gQa + a) : n ∣ 2 := by
  obtain ⟨r, s, hs⟩ := (Plate.order x hx).mp hi
  rw [hs] at he
  have h := congrArg (fun z => (qbarComplex z).im) he
  have htwo : qbarComplex 2 = 2 := by
    rw [show (2 : Qa) = 1 + 1 by norm_num, map_add, map_one]
    norm_num
  simp [Complex.mul_im, qbarComplex_gQa, htwo] at h
  have heq : (n : ℝ) * s = 2 := by
    apply mul_right_cancel₀ gRoot_im_pos.ne'
    simpa only [mul_assoc] using h
  have hℤ : (n : ℤ) * s = 2 := by exact_mod_cast heq
  exact Int.natCast_dvd_natCast.mp ⟨s, by push_cast; exact hℤ.symm⟩

omit [Plate] in
private theorem half_integral {x : Qa} {m : ℕ} (hsq : x ^ 2 = -(m : Qa))
    (hm : m % 4 = 3) : IsIntegral ℤ ((x + 1) / 2) := by
  let t : ℕ := (m + 1) / 4
  have ht : m + 1 = 4 * t := by unfold t; omega
  have ht' : (m : Qa) + 1 = 4 * t := by exact_mod_cast ht
  refine ⟨X ^ 2 - (X - C (t : ℤ)), monic_X_pow_sub (by compute_degree!), ?_⟩
  rw [eval₂_sub, eval₂_X_pow, eval₂_sub, eval₂_X, eval₂_C, eq_intCast, Int.cast_natCast]
  linear_combination hsq / 4 - ht' / 4

/-- A squarefree radicand, with no preexisting discriminant classification. -/
theorem plate_radicand (D : ℕ) (hp : 0 < D) (hD : -(D : ℤ) = gB ^ 2 + 4 * gA) :
    ∃ m : ℕ, Squarefree m ∧ (∃ z : gField, z ^ 2 = -(m : gField)) ∧
      D = if m % 4 = 3 then m else 4 * m := by
  obtain ⟨k, m, hkm, hm⟩ := exists_sq_mul_squarefree D
  have hk : k ≠ 0 := by intro hz; rw [hz] at hkm; simp at hkm; omega
  have hk' : (k : Qa) ≠ 0 := by exact_mod_cast hk
  let x : Qa := (2 * gQa - gB) / k
  have hmem : x ∈ gField :=
    div_mem (sub_mem (mul_mem (by simpa using IntermediateField.natCast_mem gField 2) gQa_mem)
      (IntermediateField.intCast_mem _ _)) (IntermediateField.natCast_mem _ _)
  have he : (k : Qa) * x = 2 * gQa + (-gB : ℤ) := by
    unfold x
    rw [mul_div_cancel₀ _ hk', Int.cast_neg, sub_eq_add_neg]
  have hsq : x ^ 2 = -(m : Qa) := by
    have hh : -(D : Qa) = (gB : Qa) ^ 2 + 4 * gA := by exact_mod_cast hD
    have hkm' : (k : Qa) ^ 2 * m = D := by exact_mod_cast hkm
    apply mul_left_cancel₀ (pow_ne_zero 2 hk')
    rw [← mul_pow, he, Int.cast_neg]
    linear_combination 4 * sq_gQa - hh + hkm'
  have hi : IsIntegral ℤ x := by
    apply IsIntegral.of_pow (by decide : 0 < 2)
    rw [hsq]
    exact (isIntegral_natCast (R := ℤ) m).neg
  have hk2 := integral_coeff hmem hi k (-gB) he
  refine ⟨m, hm, ⟨⟨x, hmem⟩, ?_⟩, ?_⟩
  · apply Subtype.ext
    simpa using hsq
  · have hk12 : k = 1 ∨ k = 2 := by
      have := Nat.le_of_dvd (by decide) hk2
      omega
    rcases hk12 with rfl | rfl
    · have heq : m = D := by simpa using hkm
      have hmod : m % 4 = 3 := by
        rcases gB_cases with h | h <;> rw [h] at hD <;> norm_num at hD
        · have hf : ¬ 2 * 2 ∣ m :=
            (Nat.squarefree_iff_prime_squarefree.mp hm) 2 Nat.prime_two
          omega
        · omega
      rw [ite_eq_left hmod, heq]
    · have hmod : m % 4 ≠ 3 := by
        intro h3
        have hmemb : (x + 1) / 2 ∈ gField :=
          div_mem (add_mem hmem (one_mem _)) (by simpa using IntermediateField.natCast_mem gField 2)
        have hn := integral_coeff hmemb (half_integral hsq h3) 4 (2 - gB) (by
          push_cast at he ⊢
          linear_combination he)
        exact absurd hn (by decide)
      rw [ite_eq_right hmod, ← hkm]
      norm_num

theorem plate_heegner (D : ℕ) (hp : 0 < D) (hD : -(D : ℤ) = gB ^ 2 + 4 * gA)
    (hpid : IsPrincipalIdealRing (𝓞 gField))
    (hc : ∀ m : ℕ, Squarefree m → (∃ z : gField, z ^ 2 = -(m : gField)) →
      classNumber gField = 1 → m ∈ ({1, 2, 3, 7, 11, 19, 43, 67, 163} : Finset ℕ)) :
    D ∈ QuadFormReduction.heegnerAbs := by
  obtain ⟨m, hm, hz, he⟩ := plate_radicand D hp hD
  have h := hc m hm hz (classNumber_eq_one_iff.mpr hpid)
  rw [he]
  fin_cases h <;> decide

end SatoTateElliptic.F387
