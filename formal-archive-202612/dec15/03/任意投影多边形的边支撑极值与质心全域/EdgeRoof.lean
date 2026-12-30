import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open MeasureTheory

namespace EdgeRoof
open Filter
-- At the middle point the two outside planes are scaled to the value v.
theorem scaledSlope (v A d a b : ℝ) (hv : 0 < v) (ha : v ≤ A)
    (hd : 0 < d) (h : A - a*d ≤ v - b*d) (hn : 0 ≤ v - b*d) :
    A*b ≤ v*a := by
  have h1 := mul_le_mul_of_nonneg_left h hv.le
  have h2 := mul_le_mul_of_nonneg_right ha hn
  apply le_of_mul_le_mul_right _ hd
  nlinarith only [h1,h2]

theorem blend (u v w : ℝ) (l : w ≤ v) (r : v ≤ u) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t*u + (1-t)*w = v := by
  rcases (le_trans l r).eq_or_lt with h | h
  · exact ⟨0,le_rfl,zero_le_one,by linarith⟩
  have hp : 0 < u-w := sub_pos.mpr h
  refine ⟨(v-w)/(u-w), div_nonneg (sub_nonneg.mpr l) hp.le,
    (div_le_one hp).mpr (by linarith), ?_⟩
  field_simp
  ring

-- D-B vanishes on the chosen slice. At the negative zero q of B this
-- difference is nonnegative. It cannot be negative at p on the same side.
theorem commonZero (p q b g Bp Dq : ℝ)
    (hp : p < b) (hq : q < b) (hB : 0 ≤ Bp) (hD : 0 ≤ Dq)
    (ap : -Bp = g*(p-b)) (aq : Dq = g*(q-b)) : Bp = 0 := by
  have hg : g ≤ 0 := by
    by_contra! h
    linarith [mul_neg_of_pos_of_neg h (sub_neg.mpr hq)]
  linarith [mul_nonneg_of_nonpos_of_nonpos hg (sub_nonpos.mpr hp.le)]

theorem radial (a d r : ℝ) :
    -a*r^3/3+d*r^4/4 = r^3*(3*(-a+r*d)-a)/12 := by ring

-- This includes cutoffs outside the support, or at an endpoint.
theorem oneSwitch {μ : Measure ℝ} [NullSingletonClass μ] (k : ℝ → ℝ) (b : ℝ)
    (hi : Integrable k μ) (hj : Integrable (fun t => t * k t) μ)
    (e : ∫ t, k t ∂μ = 0) (f : ∫ t, t * k t ∂μ = 0)
    (hs : (∀ᵐ t ∂μ, 0 ≤ (t-b)*k t) ∨ (∀ᵐ t ∂μ, (t-b)*k t ≤ 0)) :
    k =ᵐ[μ] 0 := by
  let g : ℝ → ℝ := fun t => t*k t - b*k t
  have gi : Integrable g μ := hj.sub (hi.const_mul b)
  have gz : ∫ t, g t ∂μ = 0 := by
    dsimp only [g]
    rw [integral_sub hj (hi.const_mul b), integral_const_mul, e, f, mul_zero, sub_zero]
  have ge : g =ᵐ[μ] 0 := by
    rcases hs with h | h
    · have gp : 0 ≤ᵐ[μ] g := h.mono fun t ht => by
        change 0 ≤ t*k t - b*k t
        rwa [← sub_mul]
      exact (integral_eq_zero_iff_of_nonneg_ae gp gi).mp gz
    · have gp : 0 ≤ᵐ[μ] -g := h.mono fun t ht => by
        change 0 ≤ -(t*k t - b*k t)
        rwa [neg_nonneg, ← sub_mul]
      have hn := (integral_eq_zero_iff_of_nonneg_ae gp gi.neg).mp
        (by simp only [Pi.neg_apply, integral_neg, gz, neg_zero])
      exact hn.mono fun t ht => neg_eq_zero.mp ht
  have ne : ∀ᵐ t ∂μ, t ≠ b := by
    rw [ae_iff]
    simp
  exact (ge.and ne).mono fun t ht => by
    have h : t*k t - b*k t = 0 := ht.1
    rw [← sub_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ht.2)

#print axioms scaledSlope
#print axioms blend
#print axioms commonZero
#print axioms radial
#print axioms oneSwitch
end EdgeRoof
