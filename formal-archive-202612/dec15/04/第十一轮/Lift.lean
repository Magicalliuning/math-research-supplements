import Mathlib
namespace Lift04
open Finset
set_option maxHeartbeats 400000

theorem vandermonde_extract (a b c d A B C D : ℂ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (h0 : A+B+C+D=0)
    (h1 : a*A+b*B+c*C+d*D=0)
    (h2 : a^2*A+b^2*B+c^2*C+d^2*D=0)
    (h3 : a^3*A+b^3*B+c^3*C+d^3*D=0) :
    A=0 := by
  have h : A*(a-b)*(a-c)*(a-d)=0 := by
    linear_combination h3 - (b+c+d)*h2 + (b*c+b*d+c*d)*h1 - (b*c*d)*h0
  exact ((mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right
    (sub_ne_zero.mpr had))).resolve_right (sub_ne_zero.mpr hac))).resolve_right
    (sub_ne_zero.mpr hab))

theorem disjoint_support (A B C D a c : ℂ) (ha : a ≠ 1) (hc : c ≠ 1)
    (h1 : A+B=0) (h2 : C+D=0) (h3 : A+C=0)
    (hm : A+a*B+c*C+a*c*D=0) :
    A=0 := by
  have h : A*(a-1)*(c-1)=0 := by
    linear_combination hm - a*h1 - a*c*h2 + (a*c-c)*h3
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hc))).resolve_right
    (sub_ne_zero.mpr ha)

theorem odd_sum {ι : Type} [Fintype ι] (r : Equiv.Perm ι) (d : ι → ℝ)
    (hd : ∀ i, d (r i) = -d i) : ∑ i, d i = 0 := by
  have h := Equiv.sum_comp r d
  simp only [hd, sum_neg_distrib] at h
  linarith

theorem recover_row {ι : Type} [Fintype ι] [Zero ι] [DecidableEq ι]
    (A : ι → ι → ℂ) (B : ι → ℂ)
    (F : (ι → ℂ) → ι → ℂ)
    (hi : ∀ z : ι → ℂ, ∀ x, 25*z x = ∑ i, F z i * (if i = 0 then 1 else A x i))
    (h : ∀ i, i ≠ 0 → F B i = 0) (h0 : B 0 = 0) : ∀ x, B x = 0 := by
  intro x
  have hs (y : ι) : 25 * B y = F B 0 := by
    rw [hi, Finset.sum_eq_single (0:ι)]
    · simp
    · intro b _ hb
      simp [h b hb]
    · simp
  have hz := hs 0
  rw [h0, mul_zero] at hz
  exact (mul_eq_zero.mp ((hs x).trans hz.symm)).resolve_left (by norm_num)

theorem side_arms (a b p : ℂ) (ha : a ≠ 0) (hp : p ≠ 1)
    (h : a+b=0) (h' : a+p*b=0) : False := by
  have h'' : (p-1)*b=0 := by linear_combination h' - h
  have hb := (mul_eq_zero.mp h'').resolve_left (sub_ne_zero.mpr hp)
  rw [hb, add_zero] at h
  exact ha h

noncomputable def stabilityK (q p : ℝ) : ℝ :=
  q*(q-2+8*Real.sin (Real.pi/(2*p))^2)/16

theorem stable_general (q p f z l r c w : ℝ) (hq : 0 ≤ q) (hz : 0 ≤ z) (hc : 0 ≤ c)
    (hf : (q-2)/4 ≤ f) (hl : Real.sin (Real.pi/(2*p))^2*z ≤ l)
    (hr : Real.sin (Real.pi/(2*p))^2*z ≤ r)
    (he : 4*w = f*z+l+r+c) :
    stabilityK q p * z ≤ q*w := by
  unfold stabilityK
  rw [show q*(q-2+8*Real.sin (Real.pi/(2*p))^2)/16*z =
           q*(((q-2)/4*z+Real.sin (Real.pi/(2*p))^2*z+Real.sin (Real.pi/(2*p))^2*z)/4)
        by ring]
  exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_right hf hz]) hq

theorem specialize_five :
    stabilityK 25 5 = 25*(26-Real.sqrt 5)/16 := by
  unfold stabilityK
  rw [Real.sin_sq_eq_half_sub, show 2*(Real.pi/(2*5))=Real.pi/5 by ring,
    Real.cos_pi_div_five]
  ring

theorem threshold_exact :
    37 < stabilityK 25 5 ∧ stabilityK 25 5 < 38 ∧
    25*(25-2+4*Real.sin (Real.pi/(2*5))^2)/16 < 37 := by
  rw [specialize_five, Real.sin_sq_eq_half_sub, show 2*(Real.pi/(2*5))=Real.pi/5 by ring,
    Real.cos_pi_div_five]
  have hsq := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hl : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have hu : Real.sqrt 5 < 58/25 := by nlinarith
  exact ⟨by linarith, by linarith, by linarith⟩

theorem stable_scalar (f z l r c w : ℝ) (hz : 0 ≤ z) (hc : 0 ≤ c)
    (hf : 23/4 ≤ f) (hl : (3-Real.sqrt 5)/8*z ≤ l)
    (hr : (3-Real.sqrt 5)/8*z ≤ r)
    (he : 4*w = f*z+l+r+c) :
    (26-Real.sqrt 5)/16 * z ≤ w := by
  nlinarith [mul_le_mul_of_nonneg_right hf hz]

theorem erase_37 (x : ℝ) (hx : 0 ≤ x)
    (h : 25*(26-Real.sqrt 5)/16*x ≤ 37*x) : x = 0 := by
  have hq : Real.sqrt 5 < 58/25 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
  by_contra hx0
  have hpos := lt_of_le_of_ne hx (Ne.symm hx0)
  nlinarith [mul_lt_mul_of_pos_right hq hpos]

#print axioms vandermonde_extract
#print axioms disjoint_support
#print axioms odd_sum
#print axioms recover_row
#print axioms side_arms
#print axioms stable_general
#print axioms specialize_five
#print axioms threshold_exact
#print axioms stable_scalar
#print axioms erase_37
end Lift04
