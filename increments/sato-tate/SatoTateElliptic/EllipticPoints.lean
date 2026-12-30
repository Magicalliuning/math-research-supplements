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

public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
public import Mathlib.NumberTheory.Modular

/-! # Classical modular j at the two elliptic fixed points -/

@[expose] public noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SatoTateElliptic.CMJValues

open UpperHalfPlane ModularForm ModularGroup CongruenceSubgroup SlashInvariantForm
open scoped MatrixGroups

def jFun (z : ℍ) : ℂ := E₄ z ^ 3 / ModularForm.discriminant z

lemma jFun_eq (z : ℍ) :
    jFun z = 1728 * E₄ z ^ 3 / (E₄ z ^ 3 - E₆ z ^ 2) := by
  unfold jFun
  rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq z, div_div_eq_mul_div, mul_comm]

private theorem levelOne {k : ℤ} (f : ModularForm 𝒮ℒ k) (γ : SL(2, ℤ)) (z : ℍ) :
    f (γ • z) = denom γ z ^ k * f z := by
  have : SlashInvariantFormClass (ModularForm 𝒮ℒ k) Γ(1) k :=
    Gamma_one_coe_eq_SL ▸ (inferInstance : SlashInvariantFormClass (ModularForm 𝒮ℒ k) 𝒮ℒ k)
  exact slash_action_eqn_SL'' f (mem_Gamma_one γ) z

lemma jFun_smul (γ : SL(2, ℤ)) (z : ℍ) : jFun (γ • z) = jFun z := by
  rw [jFun_eq, jFun_eq, levelOne E₄, levelOne E₆]
  have hd : denom γ z ≠ 0 := denom_ne_zero γ z
  have h4 : (denom γ z ^ (4 : ℤ)) ^ 3 = denom γ z ^ (12 : ℕ) := by norm_cast; ring
  have h6 : (denom γ z ^ (6 : ℤ)) ^ 2 = denom γ z ^ (12 : ℕ) := by norm_cast; ring
  rw [mul_pow, mul_pow, h4, h6, ← mul_sub, mul_left_comm (1728 : ℂ),
    mul_div_mul_left _ _ (pow_ne_zero _ hd)]

theorem jFun_rho : jFun ρ = 0 := by
  have h := levelOne E₄ (S * T) ρ
  have hfix : (S * T) • ρ = ρ := stabilizer_ρ.mpr (by simp)
  have hd : denom (S * T : SL(2, ℤ)) ρ = (ρ : ℂ) + 1 := by
    have h10 : (S * T : SL(2, ℤ)) 1 0 = 1 := by decide +kernel
    have h11 : (S * T : SL(2, ℤ)) 1 1 = 1 := by decide +kernel
    rw [denom_apply, h10, h11]
    norm_num
  rw [hfix, hd] at h
  have hp : ((ρ : ℂ) + 1) ^ (4 : ℤ) = -(ρ : ℂ) - 1 := by
    norm_cast
    have ht : ((ρ : ℂ) + 1) ^ 2 = ρ := by linear_combination ρ_sq
    rw [show 4 = 2 * 2 by rfl, pow_mul, ht, ρ_sq]
  have hne : -(ρ : ℂ) - 1 ≠ 1 := by
    intro h1
    have hs := ρ_sq
    have hρ : (ρ : ℂ) = -2 := by linear_combination -h1
    rw [hρ] at hs
    norm_num at hs
  rw [hp] at h
  have he : E₄ ρ = 0 := by
    apply (mul_eq_zero.mp (show (-(ρ : ℂ) - 1 - 1) * E₄ ρ = 0 by linear_combination -h)).resolve_left
    exact sub_ne_zero.mpr hne
  simp [jFun, he]

theorem jFun_I : jFun UpperHalfPlane.I = 1728 := by
  have h := levelOne E₆ S UpperHalfPlane.I
  have hfix : S • UpperHalfPlane.I = UpperHalfPlane.I := stabilizer_I.mpr (by simp)
  have hp : Complex.I ^ (6 : ℤ) = -1 := by
    norm_cast
    rw [show 6 = 2 * 3 by rfl, pow_mul, Complex.I_sq]
    norm_num
  rw [hfix, denom_S, UpperHalfPlane.coe_I, hp] at h
  have he : E₆ UpperHalfPlane.I = 0 := by linear_combination h / 2
  have hn := ModularForm.discriminant_ne_zero UpperHalfPlane.I
  rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq, he, zero_pow (by decide), sub_zero] at hn
  have h4 : E₄ UpperHalfPlane.I ^ 3 ≠ 0 := by
    intro hh
    exact hn (by rw [hh, zero_div])
  rw [jFun_eq, he, zero_pow (by decide), sub_zero, mul_div_cancel_right₀ _ h4]

end SatoTateElliptic.CMJValues
