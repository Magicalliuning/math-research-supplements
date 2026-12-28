import Mathlib

namespace E86Parallel

open Finset

theorem square (a y b c : ℝ) (ha : a = 0 ∨ a = 1)
    (hy : y = 0 ∨ y = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1)
    (h : a*y*b*c = 0) : a*(y+b+c-2) ≤ 0 := by
  rcases ha with rfl|rfl <;> rcases hy with rfl|rfl <;>
    rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> norm_num at *

theorem conditional_square (a y b c d D q : ℝ) (h : a*(y+b+c-2) ≤ 0)
    (hY : a*y = a*q) (hB : a*b = a*d) (hC : a*c = a*D) :
    a*(q+d+D-2) ≤ 0 := by linarith

theorem overlap (a y : ℝ) (ha : a ≤ 1) (hy : y ≤ 1) : a+y-1 ≤ a*y := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hy)]

theorem loss (a q d D m : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hq : q ∈ Set.Icc (0:ℝ) 1) (hs : a*(q+d+D-2) ≤ 0) :
    (d+m-1)*(a*q) ≤ q*(1-q) + max (m-D) 0 := by
  have h₁ := mul_nonpos_of_nonpos_of_nonneg hs hq.1
  have h₂ := mul_nonneg (sub_nonneg.mpr ha.2) (mul_nonneg hq.1 (sub_nonneg.mpr hq.2))
  have h₃ : a*q ≤ 1 := (mul_le_of_le_one_left hq.1 ha.2).trans hq.2
  have h₄ : a*q*(m-D) ≤ max (m-D) 0 :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg ha.1 hq.1)).trans
      (mul_le_of_le_one_left (le_max_right _ _) h₃)
  linarith

theorem threshold (q y z : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    (q-y)*z ≤ q*(1-y) := by
  have h₁ := mul_nonneg (mul_nonneg hq.1 (sub_nonneg.mpr hy.2)) (sub_nonneg.mpr hz.2)
  have h₂ := mul_nonneg (mul_nonneg (sub_nonneg.mpr hq.2) hy.1) hz.1
  linarith

theorem calibrated (m D : ℝ) : (m-D)*(if D < m then 1 else 0) = max (m-D) 0 := by
  split
  · rw [max_eq_left (by linarith), mul_one]
  · rw [max_eq_right (by linarith), mul_zero]

theorem combine (u c h r : ℝ) (hu : u ≤ c) (hh : 0 ≤ h)
    (hl : u*c ≤ h+r) (hr : r ≤ h) :
    (max u 0)^2/2 ≤ h := by
  rcases le_total u 0 with hn|hp
  · rw [max_eq_right hn]; linarith
  · rw [max_eq_left hp]; nlinarith [mul_le_mul_of_nonneg_left hu hp]

-- The assumptions are identities of moments inside one background atom.
-- z is the low-degree event. Neither independence of the four edges
-- nor independence given both sides is assumed.
theorem finite_prediction {Ω : Type*} [Fintype Ω]
    (w a q y D z : Ω → ℝ) (d m : ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1)
    (hy : ∀ i, y i ∈ Set.Icc (0:ℝ) 1) (hz : ∀ i, z i ∈ Set.Icc (0:ℝ) 1)
    (hs : ∀ i, a i*(q i+d+D i-2) ≤ 0)
    (hm : (∑ i, w i*(a i+q i-1)) = d+m-1)
    (hcal : (∑ i, w i*((q i-y i)*z i)) = ∑ i, w i*max (m-D i) 0)
    (hproj : (∑ i, w i*(q i*(1-y i))) = ∑ i, w i*(q i*(1-q i))) :
    (max (d+m-1) 0)^2/2 ≤ ∑ i, w i*(q i*(1-q i)) := by
  apply combine _ (∑ i, w i*(a i*q i)) _ (∑ i, w i*max (m-D i) 0)
  · rw [← hm]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (overlap _ _ (ha i).2 (hq i).2) (hw i)
  · exact sum_nonneg fun i _ => mul_nonneg (hw i)
      (mul_nonneg (hq i).1 (sub_nonneg.mpr (hq i).2))
  · rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have h := mul_le_mul_of_nonneg_left (loss _ _ d _ m (ha i) (hq i) (hs i)) (hw i)
    linarith
  · rw [← hcal, ← hproj]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (threshold _ _ _ (hq i) (hy i) (hz i)) (hw i)

theorem tangent (t u : ℝ) (h : 0 ≤ t) :
    2*t*u - t^2 ≤ (max u 0)^2 := by
  nlinarith [mul_le_mul_of_nonneg_left (le_max_left u 0) h, sq_nonneg (max u 0 - t)]

theorem weak (h r v u c : ℝ) (hh : 0 ≤ h) (hv : v^2 ≤ h*v)
    (hr : 4*r^2 ≤ v) (hu : u ≤ c) (hl : u*c ≤ h+r) :
    (max u 0)^2 ≤ h + Real.sqrt h/2 := by
  have h₁ : v ≤ h := by
    by_contra! hlt
    nlinarith [mul_pos (by linarith : 0 < v) (sub_pos.mpr hlt)]
  have h₂ : r ≤ Real.sqrt h/2 := by
    nlinarith [Real.sq_sqrt hh, Real.sqrt_nonneg h]
  rcases le_total u 0 with hn|hp
  · rw [max_eq_right hn]; nlinarith [Real.sqrt_nonneg h]
  · rw [max_eq_left hp]; nlinarith [mul_le_mul_of_nonneg_left hu hp]

end E86Parallel

#print axioms E86Parallel.square
#print axioms E86Parallel.conditional_square
#print axioms E86Parallel.overlap
#print axioms E86Parallel.loss
#print axioms E86Parallel.threshold
#print axioms E86Parallel.calibrated
#print axioms E86Parallel.combine
#print axioms E86Parallel.finite_prediction
#print axioms E86Parallel.tangent
#print axioms E86Parallel.weak
