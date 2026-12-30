import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Local and scalar parts of the signed degree test. No conjecture imported. -/
namespace E86Ratio
noncomputable section
open Finset

theorem corner (a b : ℤ) (ha : -1 ≤ a) (hb : -1 ≤ b)
    (ok : 1+a ≤ 0 ∨ 1+b ≤ 0) : a = -1 ∨ b = -1 := by omega

/-- Internal arcs (half loops included) already account for half the squared mass. -/
theorem score {I : Type*} (S : Finset I) (w m : I → ℝ) (A : I → I → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hA : ∀ i ∈ S, ∀ j ∈ S, A i j + A j i = 1)
    (hm : ∀ i ∈ S, (∑ j ∈ S, w j * A i j) ≤ m i) :
    (∑ i ∈ S, w i)^2 ≤ 2 * ∑ i ∈ S, w i * m i := by
  let D := fun i j => w i * (w j * A i j)
  have eq : (∑ i ∈ S, ∑ j ∈ S, D i j) + (∑ i ∈ S, ∑ j ∈ S, D j i)
      = (∑ i ∈ S, w i)^2 := by
    rw [← sum_add_distrib, sq, sum_mul]
    refine sum_congr rfl ?_
    intro i hi
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl ?_
    intro j hj
    dsimp [D]
    linear_combination w i * w j * hA i hi j hj
  have sw : (∑ i ∈ S, ∑ j ∈ S, D j i) = ∑ i ∈ S, ∑ j ∈ S, D i j :=
    sum_comm
  rw [sw, ← two_mul] at eq
  rw [← eq]
  gcongr with i hi
  dsimp [D]
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hm i hi) (hw i hi)

def capIntegral (p u : ℝ) := if u ≤ p then p*u - u^2/2 else p^2/2

theorem cap_minimum (p u b : ℝ) (hb : b ≤ p) :
    capIntegral p u ≤ b^2/2 + (p-b)*u := by
  unfold capIntegral
  split
  · nlinarith [sq_nonneg (b-u)]
  · nlinarith [sq_nonneg (p-b)]

/-- The truncation comparison, directly over every finite neighbourhood. -/
theorem truncation {I : Type*} (P : Finset I) (w m : I → ℝ)
    (hw : ∀ i ∈ P, 0 ≤ w i)
    (h : ∀ S ⊆ P, (∑ i ∈ S, w i)^2 ≤ 2 * ∑ i ∈ S, w i * m i)
    (u : ℝ) :
    capIntegral (∑ i ∈ P, w i) u ≤ ∑ i ∈ P, w i * min (m i) u := by
  let S := P.filter (fun i => m i ≤ u)
  have hs : S ⊆ P := filter_subset _ _
  have sb := sum_le_sum_of_subset_of_nonneg hs (fun i hi _ => hw i hi)
  apply le_trans (cap_minimum _ _ _ sb)
  have eq : (∑ i ∈ P, w i * min (m i) u) =
      (∑ i ∈ S, w i * m i) + ((∑ i ∈ P, w i) - ∑ i ∈ S, w i) * u := by
    rw [sub_mul, add_sub_left_comm, sum_mul, sum_mul, ← sum_sub_distrib]
    simp only [S, sum_filter]
    rw [← sum_add_distrib]
    refine sum_congr rfl ?_
    intro i _
    by_cases hi : m i ≤ u
    · simp [hi]
    · simp [hi, min_eq_right (le_of_not_ge hi)]
  rw [eq]
  linarith only [h S hs]

def test (d t : ℝ) := if t ≤ d then t-(d+1/d)/2 else (d+1/d)/2-1/t

theorem reciprocal (d t : ℝ) (hd : 1 ≤ d) (ht : 0 < t) :
    test d t + test d (1/t) ≤ 0 := by
  have hd' : 0 < d := by linarith
  unfold test
  split_ifs with a b b
  · have lower := (div_le_iff₀ ht).mp b
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr lower)]
  · rw [one_div_one_div]
    linarith
  · linarith
  · have lower := (lt_div_iff₀ ht).mp (lt_of_not_ge b)
    nlinarith only [lower, mul_le_mul_of_nonneg_left (le_of_not_ge a) hd'.le,
      hd, sq_nonneg (d-1)]

/-- Right branch of the antiderivative meets its zero at 2d. -/
theorem root (d : ℝ) (hd : 1 < d) (h : d^2 = 2 * Real.log 2) :
    ((d+1/d)/2)*(2*d) - d^2/2 - 1 - Real.log (2*d/d) = 0 := by
  have hn : d ≠ 0 := by linarith
  rw [mul_div_cancel_right₀ _ hn]
  field_simp
  nlinarith

/-- One-sided logarithmic remainder, including the exact quadratic coefficient. -/
theorem log_penalty (z : ℝ) (hz : 0 < z) (hu : z ≤ 1) :
    (1-z)^2/2 ≤ z-1-Real.log z := by
  let g := fun x : ℝ => Real.log x - (x-1) + (x-1)^2/2
  have derivG (x : ℝ) (hx : 0 < x) : HasDerivAt g (x⁻¹-1+(x-1)) x := by
    have h := (hasDerivAt_id' x).sub_const (1:ℝ)
    convert ((Real.hasDerivAt_log hx.ne').sub h).add ((h.fun_pow 2).div_const 2) using 1 <;>
      first | rfl | ring
  have hm : MonotoneOn g (Set.Ioi 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi (0:ℝ))
      (f' := fun x => x⁻¹-1+(x-1))
    · exact fun x hx => (derivG x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (derivG x (interior_subset hx)).hasDerivWithinAt
    · intro x hx
      have hp : 0 < x := interior_subset hx
      apply le_of_mul_le_mul_left _ hp
      rw [mul_add, mul_sub, mul_inv_cancel₀ hp.ne']
      nlinarith [sq_nonneg (x-1)]
  have he := hm (show z ∈ Set.Ioi (0:ℝ) from hz) (show (1:ℝ) ∈ Set.Ioi 0 by simp) hu
  simp only [g, Real.log_one] at he
  nlinarith

def primitive (d s : ℝ) :=
  if s ≤ d then s^2/2 - ((d+1/d)/2)*s
  else ((d+1/d)/2)*s - d^2/2 - 1 - Real.log (s/d)

/-- Global strengthened supporting line for the explicit primitive. -/
theorem tangent (d s : ℝ) (hd : 1 < d) (h : d^2 = 2 * Real.log 2) :
    d/2*(s-2*d) + max (2*d-s) 0 ^ 2 / (2*(2*d)^2) ≤ primitive d s := by
  have hd' : 0 < d := by linarith
  unfold primitive
  split
  next hs =>
    rw [max_eq_left (by linarith : 0 ≤ 2*d-s)]
    have hl := log_penalty (1/2) (by norm_num) (by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at hl
    have hq : 0 ≤ d^2/2-5/8 := by linarith
    have hs' : 0 ≤ (d-s)/(4*d) := div_nonneg (by linarith) (by positivity)
    have hp : 0 ≤ (s-d)^2*(4*d^2-1)/(8*d^2) :=
      div_nonneg (mul_nonneg (sq_nonneg _) (by nlinarith)) (by positivity)
    apply sub_nonneg.mp
    convert add_nonneg (add_nonneg hq hs') hp using 1 <;> first | rfl | (field_simp; ring)
  next hs =>
    have hs' : 0 < s := by linarith
    have he : (d+1/d)/2*s - d^2/2 - 1 - Real.log (s/d) =
        d/2*(s-2*d) + (s/(2*d)-1-Real.log (s/(2*d))) := by
      rw [Real.log_div hs'.ne' hd'.ne', Real.log_div hs'.ne' (by positivity),
        Real.log_mul (by norm_num) hd'.ne', ← (show d^2/2 = Real.log 2 by linarith)]
      field_simp
      ring
    rw [he]
    apply add_le_add_right
    have hp : 0 < s/(2*d) := by positivity
    rcases le_total s (2*d) with hu|hu
    · rw [max_eq_left (by linarith : 0 ≤ 2*d-s)]
      convert log_penalty _ hp (by rw [div_le_iff₀ (by positivity)] ; linarith) using 1
      field_simp
    · rw [max_eq_right (by linarith : 2*d-s ≤ 0)]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
      linarith [Real.log_le_sub_one_of_pos hp]

/-- Consequence of the mean neighbour test and Cauchy-Schwarz. -/
theorem deficit (r v w z : ℝ) (hr : 2 ≤ r) (hv : 0 < v)
    (hz : (r/2-1)*v ≤ z) (hcs : z^2 ≤ v*w) : (r/2-1)^2*v ≤ w := by
  have hn : 0 ≤ (r/2-1)*v := mul_nonneg (by linarith) hv.le
  have ht := le_trans (pow_le_pow_left₀ hn hz 2) hcs
  apply le_of_mul_le_mul_right _ hv
  nlinarith only [ht]

theorem corrected (r p m v w : ℝ) (hr : 2 ≤ r)
    (h₁ : (r/2-1)^2*v ≤ w) (h₂ : w/(2*r^2) ≤ (r/4)*(r*m-p)) :
    p + (r-2)^2/(2*r^3)*v ≤ r*m := by
  have hr' : 0 < r := by linarith
  have h := (div_le_iff₀ (by positivity : 0 < 2*r^2)).mp h₂
  field_simp
  nlinarith only [h, h₁]

theorem price (r c p q l : ℝ) (hr : 0 < r) (hc : 0 < c) (hl : 0 < l)
    (h : p+c*p^2 ≤ r*q) :
    p-l*q ≤ (r-l)^2/(4*l*c*r) := by
  apply (le_div_iff₀ (by positivity : 0 < 4*l*c*r)).mpr
  nlinarith only [sq_nonneg (2*l*c*p-(r-l)), mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ 4*l^2*c)]

/-- Lower and upper row deficits of one fixed flow differ by a margin. -/
theorem two_margins {I : Type*} [Fintype I] (x u : I → ℝ) (s p : ℝ) :
    (p - (∑ i, x i) + (∑ i, max (x i - s*u i) 0)) - (p-s*(∑ i, u i)) =
    ∑ i, max (s*u i - x i) 0 := by
  rw [mul_sum]
  have h : (∑ i, max (x i-s*u i) 0) - (∑ i, max (s*u i-x i) 0) =
      (∑ i, x i) - (∑ i, s*u i) := by
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro i _
    rcases le_total (x i) (s*u i) with hi|hi
    · rw [max_eq_right (sub_nonpos.mpr hi), max_eq_left (sub_nonneg.mpr hi)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr hi), max_eq_right (sub_nonpos.mpr hi)]
      ring
  linarith only [h]

/-- First variation at two sources of unequal load. -/
theorem variation (x y u v t : ℝ) (hu : 0 < u) (hv : 0 < v) (ht : 0 < t)
    (small : (u+v)*t < 2*(u*y-v*x)) :
    (x+t)^2/u + (y-t)^2/v < x^2/u + y^2/v := by
  field_simp
  nlinarith only [mul_lt_mul_of_pos_left small ht]

/-- A cut that saturates reachable columns and outgoing arcs witnesses the
    positive-side deficit exactly. The variables are masses on the cut. -/
theorem tight_cut (s p heavyWeight full rows fromLight fromHeavy cap : ℝ)
    (total : rows = fromLight + fromHeavy) (sat : fromLight = full + cap) :
    p - rows + (fromHeavy - s*heavyWeight) = (p-full)-s*heavyWeight-cap := by linarith

/-- After rescaling by the critical price, both row deviations vanish
    if the interval-width and the two tails vanish at the stated rate. -/
theorem row_deviation (s r u x : ℝ) (hs : s ≤ r) (hu : 0 ≤ u) :
    |x-r*u| ≤ max (s*u-x) 0 + (r-s)*u + max (x-r*u) 0 := by
  have h := mul_le_mul_of_nonneg_right hs hu
  rw [abs_le]
  constructor <;> linarith [le_max_left (s*u-x) 0, le_max_right (s*u-x) 0,
    le_max_left (x-r*u) 0, le_max_right (x-r*u) 0]

end
end E86Ratio

#print axioms E86Ratio.corner
#print axioms E86Ratio.score
#print axioms E86Ratio.cap_minimum
#print axioms E86Ratio.truncation
#print axioms E86Ratio.reciprocal
#print axioms E86Ratio.root
#print axioms E86Ratio.log_penalty
#print axioms E86Ratio.tangent
#print axioms E86Ratio.deficit
#print axioms E86Ratio.corrected
#print axioms E86Ratio.price
#print axioms E86Ratio.two_margins
#print axioms E86Ratio.variation
#print axioms E86Ratio.tight_cut
#print axioms E86Ratio.row_deviation
