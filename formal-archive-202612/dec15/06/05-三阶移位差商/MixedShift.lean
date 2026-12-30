import Mathlib

/-! Local algebraic and analytic steps only. No statement of H1 is asserted. -/
namespace A402459.MixedShift

section
variable {K : Type*} [CommRing K]

theorem first_order (δ w a b c A B C : K) (h : δ^2 = 0) :
    (A-w*a*δ)*(B-w*b*δ)*(C-w*c*δ) - A*B*C =
      -δ*w*(a*B*C + b*A*C + c*A*B) := by
  linear_combination (w^2*(a*b*C+a*c*B+b*c*A)-w^3*a*b*c*δ) * h

theorem lift_pair (L w a b c A B C : K) :
    -w*(a*B*C+(b+L)*A*C+(c-L)*A*B) - (-w*(a*B*C+b*A*C+c*A*B))
      = L*w*A*(B-C) := by ring

theorem two_words (L s M U : K) :
    L*2*M*(s+L-U) - 2*(L*1*M*(s-U)) = 2*L^2*M := by ring

theorem mod_factors (x y d e : K) (hd : d = y-x) (he : e = y+x) :
    4*x^2-e^2 = d*(d-2*e) ∧ 4*x^2-d^2 = e*(e-2*d) := by
  rw [hd,he]
  constructor <;> ring

theorem phase_product (u v : K) :
    u*v - u - v + 1 = (u-1)*(v-1) := by ring

theorem fourier_telescoping (z a b : K) (h : z*a = a-b) :
    (1-z)*a=b := by linear_combination -h
end

theorem pair_decode {K : Type*} [Field K] (z a b c d : K)
    (h0 : z ≠ 0) (h1 : z ≠ 1) (hm : z ≠ -1)
    (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1)
    (hc : c=0 ∨ c=1) (hd : d=0 ∨ d=1)
    (h : a-z*b=c-z*d) : a=c ∧ b=d := by
  by_cases hb' : b = d
  · rw [hb'] at h
    exact ⟨(sub_left_inj).mp h, hb'⟩
  have h : a-c = z*(b-d) := by linear_combination h
  have hbv : b-d=1 ∨ b-d= -1 := by
    rcases hb with rfl|rfl <;> rcases hd with rfl|rfl <;> first | exact False.elim (hb' rfl) | simp
  have hav : a-c=0 ∨ a-c=1 ∨ a-c= -1 := by
    rcases ha with rfl|rfl <;> rcases hc with rfl|rfl <;> simp
  rw [h] at hav
  rcases hbv with e|e <;> rw [e] at hav <;> simp [h0,h1,hm,neg_eq_iff_eq_neg] at hav

theorem antipode {K : Type*} [Field K] (a b : K)
    (h2 : (2:K) ≠ 0) (h : a - (-1)*a = b - (-1)*b) : a=b := by
  apply mul_left_cancel₀ h2
  linear_combination h

theorem three_distinct {K : Type*} [Field K] (z : K)
    (hp : z ≠ 0) (h1 : z ≠ 1) (hn : z ≠ -1)
    (ha : z ≠ -2) (hb : 2*z ≠ -1) :
    (1-z) ≠ z*(1-z) ∧ (1-z) ≠ -(z*(1-z)) ∧
    (1-z) ≠ z^2-1 ∧ (1-z) ≠ -(z^2-1) ∧
    z*(1-z) ≠ z^2-1 ∧ z*(1-z) ≠ -(z^2-1) := by
  have hnz : 1-z ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  rw [show z^2-1 = (-(z+1))*(1-z) by ring]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro h
  · apply h1; apply mul_right_cancel₀ hnz; linear_combination -h
  · apply hn; apply mul_right_cancel₀ hnz; linear_combination h
  · apply ha; apply mul_right_cancel₀ hnz; linear_combination h
  · apply hp; apply mul_right_cancel₀ hnz; linear_combination -h
  · apply hb; apply mul_right_cancel₀ hnz; linear_combination h
  · have he : (1:K)=0 := mul_right_cancel₀ hnz (by linear_combination -h)
    exact one_ne_zero he

theorem ratio_gap (c : ℝ) (hc : 11/12 ≤ c) :
    1/(2*c) + 1/(4*c^2-1) < 1 := by
  have h : (11:ℝ)/6 ≤ 2*c := by linarith
  have h' : (85:ℝ)/36 ≤ 4*c^2-1 := by nlinarith [sq_nonneg (c-11/12)]
  calc
    _ ≤ 1/((11:ℝ)/6) + 1/((85:ℝ)/36) :=
      add_le_add (one_div_le_one_div_of_le (by norm_num) h)
        (one_div_le_one_div_of_le (by norm_num) h')
    _ < 1 := by norm_num

theorem trig_gap (θ : ℝ) (h : 0 < θ) (h' : θ ≤ Real.pi/11) :
    Real.sin θ / Real.sin (2*θ) + Real.sin θ / Real.sin (3*θ) < 1 := by
  have hπ : Real.pi < 4 := Real.pi_lt_four
  have hs : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi h (by linarith)).ne'
  have hc : 11/12 ≤ Real.cos θ := by
    have ht : θ ≤ 4/11 := by linarith
    have hb : θ^2 ≤ (4/11:ℝ)^2 := by nlinarith
    have hl : 1 - θ^2/2 ≤ Real.cos θ := Real.one_sub_sq_div_two_le_cos
    linarith
  rw [Real.sin_two_mul, Real.sin_three_mul]
  rw [show 2*Real.sin θ*Real.cos θ = Real.sin θ*(2*Real.cos θ) by ring]
  have hh : 3*Real.sin θ - 4*Real.sin θ^3 = Real.sin θ*(4*Real.cos θ^2-1) := by
    linear_combination (-4*Real.sin θ) * Real.sin_sq_add_cos_sq θ
  rw [hh, show Real.sin θ / (Real.sin θ*(2*Real.cos θ)) = 1 / (2*Real.cos θ) by
        rw [← mul_div_mul_left 1 (2*Real.cos θ) hs, mul_one],
      show Real.sin θ / (Real.sin θ*(4*Real.cos θ^2-1)) = 1 / (4*Real.cos θ^2-1) by
        rw [← mul_div_mul_left 1 (4*Real.cos θ^2-1) hs, mul_one]]
  exact ratio_gap _ hc

#print axioms first_order
#print axioms lift_pair
#print axioms two_words
#print axioms mod_factors
#print axioms phase_product
#print axioms fourier_telescoping
#print axioms pair_decode
#print axioms antipode
#print axioms three_distinct
#print axioms ratio_gap
#print axioms trig_gap
end A402459.MixedShift
