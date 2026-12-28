import Mathlib

namespace TraceTransfer

open scoped RealInnerProductSpace

theorem pair (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R Z : E) (L a : ℝ) (h : ⟪R, Z⟫ ≤ a) (hL : ‖R-Z‖ ≤ L) :
    ‖R‖ ^ 2 + ‖Z‖ ^ 2 ≤ L^2 + 2*a := by
  have hsq : ‖R-Z‖ ^ 2 ≤ L^2 := by
    exact pow_le_pow_left₀ (norm_nonneg _) hL 2
  rw [norm_sub_sq_real] at hsq
  linarith

theorem good_diff (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (X Y : E) (x y : F) (H : ℝ) (hc : ⟪X,Y⟫ = ⟪x,y⟫)
    (h : ‖X‖^2+‖Y‖^2-(‖x‖^2+‖y‖^2) ≤ H) :
    ‖X-Y‖^2 ≤ H + ‖x-y‖^2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real]
  linarith

theorem charge (a b k : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : k ≤ 2*b) :
    a + 2*Real.sqrt (a*b) ≤ 2*(a+b) ∧
    4*Real.sqrt (2*k*a) ≤ 4*(a+b) := by
  constructor
  · have hs : Real.sqrt (a*b) ≤ (a+b)/2 := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity, by nlinarith [sq_nonneg (a-b)]⟩
    linarith
  · have hs : Real.sqrt (2*k*a) ≤ a+b := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity, by nlinarith [sq_nonneg (a-b), mul_le_mul_of_nonneg_right he ha]⟩
    linarith

theorem cost (M u v : ℝ) (hu : u^2 = 2*M) :
    -v^2/2 + 6*u*v + (1+8+4+12+4)*M ≤ 65*M := by
  nlinarith [sq_nonneg (v-6*u)]

theorem absorb (S M J t : ℝ) (hs : 0 ≤ S) (hm : 0 ≤ M) (ht : 0 < t) :
    4*J*Real.sqrt (M*S/t) ≤ S/2 + 8*J^2*M/t := by
  rw [show M*S/t = (M/t)*S by ring,
      Real.sqrt_mul (div_nonneg hm ht.le)]
  have tmp := sq_nonneg (Real.sqrt S - 4*J*Real.sqrt (M/t))
  rw [sub_sq, mul_pow, Real.sq_sqrt hs, Real.sq_sqrt (div_nonneg hm ht.le)] at tmp
  rw [show 8*J^2*M/t = (4*J)^2*(M/t)/2 by ring]
  linarith only [tmp]

theorem coeff (t : ℝ) (lo : 384/1000 ≤ t) (hi : t ≤ 385/1000) :
    (1-t)*(65+3/2*(1+2/t))+8*(1-t)^2/t < 54 ∧
    (1-t)*Real.sqrt 8 < 7/4 := by
  have ht : 0 < t := by linarith
  constructor
  · field_simp
    nlinarith [sq_nonneg (t-384/1000)]
  · have rt : Real.sqrt 8 ≤ 283/100 := by
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    nlinarith

theorem witness_loss (t r : ℝ) (ht : 0 < t) (hu : t < 2/5)
    (hr : 0 < r) (hr' : r ≤ 1) :
    1+r^2-(1+t)*(1-r/2)-(2/t)*(r/2) < 0 := by
  have h : 1/t > 5/2 := by rw [gt_iff_lt, lt_div_iff₀ ht]; linarith
  rw [show (2/t)*(r/2) = 1/t*r by ring]
  nlinarith

#print axioms pair
#print axioms good_diff
#print axioms charge
#print axioms cost
#print axioms absorb
#print axioms coeff
#print axioms witness_loss

end TraceTransfer
