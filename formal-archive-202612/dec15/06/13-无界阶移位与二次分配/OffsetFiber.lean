import Mathlib

/-! Checks for the limiting size obstruction and the prime-power fibres. -/
namespace A402459.OffsetFiber
open Finset

theorem scaleLimit (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 1 / 3 ≤ x^2) (hb : x^2 ≤ 1 / 2) (hc : y^2 = x^2 + 1 / 2) :
    1 / 16 < (y-x)^2 ∧ (y-x)^2 < 1 / 8 := by
  have hl : 57/100 < x := by nlinarith
  have hu : x < 3/4 := by nlinarith
  have yl : 9/10 < y := by nlinarith
  have yu : y ≤ 1 := by nlinarith
  have hprod : (y-x)*(y+x) = 1/2 := by nlinarith
  have h₁ : 1/4 < y-x := by
    by_contra! h'
    have h := mul_le_mul_of_nonneg_right h' (show 0 ≤ y+x by linarith)
    linarith
  have h₂ : y-x < 7/20 := by
    by_contra! h'
    have h := mul_le_mul_of_nonneg_right h' (show 0 ≤ y+x by linarith)
    linarith
  constructor <;> nlinarith

theorem noTwoPower (n : ℤ) :
    ¬(1 / 16 < (2 : ℝ)^n ∧ (2 : ℝ)^n < 1 / 8) := by
  have mono : StrictMono (fun z : ℤ => (2 : ℝ)^z) :=
    zpow_right_strictMono₀ (by norm_num)
  rintro ⟨h₁,h₂⟩
  rcases le_or_gt n (-4) with h|h
  · have hh := mono.monotone h
    norm_num at hh
    linarith
  · have hh := mono.monotone (show (-3 : ℤ) ≤ n by omega)
    norm_num at hh
    linarith

theorem topCoefficient (f c : ℕ → ℤ) (N : ℕ)
    (h : ∀ j < N, (∑ i ∈ range j, f i) < f j)
    (hn : ∀ j < N, 0 ≤ f j)
    (hc : ∀ j < N, |c j| ≤ 1)
    (hs : ∑ i ∈ range N, c i * f i = 0) : ∀ i < N, c i = 0 := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [sum_range_succ] at hs
    have hb : |∑ i ∈ range N, c i * f i| < f N := by
      apply lt_of_le_of_lt _ (h N (by omega))
      apply le_trans (abs_sum_le_sum_abs _ _)
      refine sum_le_sum fun i hi => ?_
      have hh := mem_range.mp hi
      have hfi := hn i (by omega)
      rw [abs_mul, abs_of_nonneg hfi]
      exact (mul_le_mul_of_nonneg_right (hc i (by omega)) hfi).trans (by simp)
    have hz : c N = 0 := by
      have he : ∑ i ∈ range N, c i * f i = -(c N * f N) := by linarith
      rw [he, abs_neg, abs_mul, abs_of_nonneg (hn N (by omega))] at hb
      by_contra hne
      have hh : 1 ≤ |c N| := by
        have hpos : 0 < |c N| := abs_pos.mpr hne
        omega
      nlinarith [hn N (by omega)]
    rw [hz, zero_mul, add_zero] at hs
    intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl|hl
    · exact ih (fun j hj => h j (by omega)) (fun j hj => hn j (by omega))
        (fun j hj => hc j (by omega)) hs i hl
    · exact hl.symm ▸ hz

theorem offsetIdentity {K : Type*} [CommRing K] (B M C A Q m c : K)
    (h₁ : B * M = A + Q * C) (h₂ : B * m = A + Q * c) :
    B * (M - m) = Q * (C - c) := by linear_combination h₁ - h₂

theorem fibreSum (d e B A C Q : ℚ)
    (h : B*(e-d)^2 = 4*A + 4*Q*C) (hq : 2*d*e=Q) :
    B*(d^2+e^2)-4*A=Q*(4*C+B) := by linear_combination h + B*hq

#print axioms scaleLimit
#print axioms noTwoPower
#print axioms topCoefficient
#print axioms offsetIdentity
#print axioms fibreSum

end A402459.OffsetFiber
