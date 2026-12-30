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

import SatoTateElliptic.Defs
import SatoTateElliptic.QuadFormReduction
import SatoTateElliptic.EllipticPoints
import SerreUniformity.IntegralTable

/-!
# The thirteen integral values for the reduced CM parameters

The eleven Fourier bounds come from the companion D01 project by Liuning
Peng, at commit 43fbec4d98ce344d42b4e6a0eac1230ba3e479fb. Integrality
and the list of possible order discriminants remain explicit inputs.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SatoTateElliptic.CMJValues

open UpperHalfPlane ModularGroup SatoTateConjecture
open Function.Periodic (qParam)
open scoped MatrixGroups

theorem qParam_principal {D : ℕ} {τ : ℍ}
    (he : (τ : ℂ) = (((D % 2 : ℕ) : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2) :
    qParam 1 τ = SerreUniformity.signedQ D := by
  have hx : 2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) =
      (((D % 2 : ℕ) : ℂ) * (Real.pi * Complex.I)) + (-(Real.pi * Real.sqrt D : ℝ) : ℂ) := by
    rw [he]
    push_cast
    linear_combination (Real.pi : ℂ) * (Real.sqrt D : ℂ) * Complex.I_sq
  rw [qParam, Complex.ofReal_one, div_one, hx, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I,
    ← Complex.ofReal_neg, ← Complex.ofReal_exp, SerreUniformity.signedQ]
  simp only [Complex.ofReal_mul]
  rcases Nat.mod_two_eq_zero_or_one D with h | h <;> simp [h]

theorem table_at_principal {D : ℕ} (hd : D ∈ QuadFormReduction.cm13Abs)
    {τ : ℍ} (he : (τ : ℂ) = (((D % 2 : ℕ) : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2)
    {z : ℤ} (hz : (z : ℂ) = jFun τ) : (z : ℚ) ∈ cmJInvariants := by
  by_cases h3 : D = 3
  · subst D
    have he3 : τ = T • ρ := by
      apply UpperHalfPlane.ext
      rw [he, modular_T_smul, coe_vadd]
      apply Complex.ext <;> norm_num [ρ, Complex.mul_re, Complex.mul_im]
    rw [he3, jFun_smul, jFun_rho] at hz
    have hez : z = 0 := by exact_mod_cast hz
    rw [hez]
    norm_num [cmJInvariants]
  by_cases h4 : D = 4
  · subst D
    have he4 : τ = UpperHalfPlane.I := by
      apply UpperHalfPlane.ext
      rw [he, UpperHalfPlane.coe_I, show (4 % 2 : ℕ) = 0 by decide]
      have hsq : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
        rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq]
      push_cast
      ring
    rw [he4, jFun_I] at hz
    have hez : z = 1728 := by exact_mod_cast hz
    rw [hez]
    norm_num [cmJInvariants]
  have hlist : D ∈ ([7, 8, 11, 12, 16, 19, 27, 28, 43, 67, 163] : List ℕ) := by
    simpa [QuadFormReduction.cm13Abs, h3, h4] using hd
  have ht := SerreUniformity.integer_value_table hlist (qParam_principal he) hz.symm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [cmJInvariants]

theorem table_of_primitive {D : ℕ} (hd : D ∈ QuadFormReduction.cm13Abs)
    (f : QuadFormReduction.PosQuadForm D) (hp : f.IsPrimitive) (hpos : 0 < D)
    {z : ℤ} (hz : (z : ℂ) = jFun (f.root hpos)) : (z : ℚ) ∈ cmJInvariants := by
  obtain ⟨γ, hγ⟩ := QuadFormReduction.PosQuadForm.exists_sl2z_equiv_tauNeg_of_cm13 hd f hp
  exact table_at_principal hd hγ (hz.trans (jFun_smul γ (f.root hpos)).symm)

end SatoTateElliptic.CMJValues
