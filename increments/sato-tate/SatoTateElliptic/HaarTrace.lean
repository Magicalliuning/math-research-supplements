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

public import SatoTateElliptic.MomentLaw
public import SatoTateElliptic.Semicircle
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Group.Units

/-! # Trace distribution on SU(2) by three one-parameter subgroups -/

@[expose] public noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SatoTateElliptic.HaarTrace

open Matrix MeasureTheory Real
open scoped ComplexConjugate

local notation "G" => GL (Fin 2) ℂ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ

variable (U : Subgroup G)
  (hU : ∀ g, g ∈ U ↔ g.val.det = 1 ∧ g.val.conjTranspose * g.val = 1)

private def rot (z w : ℂ) : Mat := !![z, w; -conj w, conj z]

include hU in
private lemma has_rot (z w : ℂ) (h : z * conj z + w * conj w = 1) :
    ∃ u : U, u.val.val = rot z w := by
  have hd : (rot z w).det = 1 := by
    rw [Matrix.det_fin_two]
    simp [rot, sub_eq_add_neg]
    linear_combination h
  have h1 : (rot z w)ᴴ * rot z w = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rot, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | ring1 | linear_combination h
  have h2 : rot z w * (rot z w)ᴴ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rot, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | ring1 | linear_combination h
  let g : G := ⟨rot z w, (rot z w)ᴴ, h2, h1⟩
  exact ⟨⟨g, (hU g).mpr ⟨hd, h1⟩⟩, rfl⟩

include hU in
private lemma first_column (u : U) :
    u.val.val.trace.re / 2 = (u.val.val 0 0).re ∧
    (u.val.val 0 0).re ^ 2 + (u.val.val 0 0).im ^ 2 +
    (u.val.val 1 0).re ^ 2 + (u.val.val 1 0).im ^ 2 = 1 := by
  obtain ⟨hd, hh⟩ := (hU u.val).mp u.property
  have h00 := congrFun (congrFun hh 0) 0
  have h01 := congrFun (congrFun hh 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
  rw [Matrix.det_fin_two] at hd
  have hr : conj (u.val.val 0 0) = u.val.val 1 1 := by
    linear_combination (u.val.val 1 1) * h00 - (u.val.val 1 0) * h01 -
      conj (u.val.val 0 0) * hd
  constructor
  · rw [Matrix.trace_fin_two, ← hr, Complex.add_re, Complex.conj_re]
    ring
  · have hre := congrArg Complex.re h00
    simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.one_re] at hre
    linear_combination hre

private lemma cs (t : ℝ) :
    ((cos t : ℂ) - (sin t : ℂ) * Complex.I) * conj ((cos t : ℂ) - (sin t : ℂ) * Complex.I) = 1 := by
  apply Complex.ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin, Complex.mul_re, Complex.mul_im] <;>
    first | ring1 | nlinarith [Real.sin_sq_add_cos_sq t]

include hU in
theorem distribution [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    (ν : Measure U) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] :
    ν.map (fun u : U => u.val.val.trace.re / 2) = Semicircle.μ := by
  let X (u : U) := (u.val.val 0 0).re
  let Y (u : U) := (u.val.val 0 0).im
  let Z (u : U) := (u.val.val 1 0).re
  let W (u : U) := (u.val.val 1 0).im
  have hmat : Continuous (fun u : U => u.val.val) :=
    Units.continuous_val.comp continuous_subtype_val
  have hX : Continuous X := Complex.continuous_re.comp (hmat.matrix_elem 0 0)
  have hY : Continuous Y := Complex.continuous_im.comp (hmat.matrix_elem 0 0)
  have hZ : Continuous Z := Complex.continuous_re.comp (hmat.matrix_elem 1 0)
  have hW : Continuous W := Complex.continuous_im.comp (hmat.matrix_elem 1 0)
  have hfun : (fun u : U => u.val.val.trace.re / 2) = X := funext (fun u => (first_column U hU u).1)
  rw [hfun]
  refine Rotation.law_of_plane_rotations hX hY hZ hW (fun u => (first_column U hU u).2)
    ?_ ?_ ?_ Semicircle.support Semicircle.mean_zero Semicircle.recurrence
  · intro t
    obtain ⟨r, hr⟩ := has_rot U hU ((cos t : ℂ) - (sin t : ℂ) * Complex.I) 0
      (by rw [cs, zero_mul, add_zero])
    refine ⟨(r * ·), ⟨(show Continuous (fun u : U => r * u) from continuous_const.mul continuous_id).measurable, map_mul_left_eq_self ν r⟩, ?_, ?_⟩ <;> intro u <;>
      simp [X, Y, Subgroup.coe_mul, Units.val_mul, hr, rot, Matrix.mul_apply,
        Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin, Complex.mul_re, Complex.mul_im] <;> ring
  · intro t
    obtain ⟨r, hr⟩ := has_rot U hU (cos t) (sin t)
      (by simp only [Complex.conj_ofReal]; exact_mod_cast
        (show cos t * cos t + sin t * sin t = 1 by nlinarith [Real.sin_sq_add_cos_sq t]))
    refine ⟨(r * ·), ⟨(show Continuous (fun u : U => r * u) from continuous_const.mul continuous_id).measurable, map_mul_left_eq_self ν r⟩, ?_, ?_⟩ <;> intro u <;>
      simp [X, Z, Subgroup.coe_mul, Units.val_mul, hr, rot, Matrix.mul_apply,
        Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin, Complex.mul_re, Complex.mul_im] <;> ring
  · intro t
    obtain ⟨r, hr⟩ := has_rot U hU (cos t) (-(sin t : ℂ) * Complex.I)
      (by apply Complex.ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin, Complex.mul_re, Complex.mul_im] <;>
        first | ring1 | nlinarith [Real.sin_sq_add_cos_sq t])
    refine ⟨(r * ·), ⟨(show Continuous (fun u : U => r * u) from continuous_const.mul continuous_id).measurable, map_mul_left_eq_self ν r⟩, ?_, ?_⟩ <;> intro u <;>
      simp [X, W, Subgroup.coe_mul, Units.val_mul, hr, rot, Matrix.mul_apply,
        Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin, Complex.mul_re, Complex.mul_im] <;> ring

end SatoTateElliptic.HaarTrace
