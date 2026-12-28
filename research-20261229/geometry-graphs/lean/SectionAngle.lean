import RadialPolar
import Mathlib.Analysis.Real.Pi.Bounds

/-! Angular contribution of the three rotated truncations. -/
noncomputable section
open Set MeasureTheory Real
namespace FourSection

lemma cos_small {x : ℝ} (hn : 0 ≤ x) (hx : x ≤ π/12) :
    24/25 ≤ cos x ∧ 12/25*x^2 ≤ 1-cos x := by
  have hx' : x ≤ 21/80 := by linarith [Real.pi_lt_d2]
  have hq : x^2 ≤ (21/80:ℝ)^2 := by nlinarith
  have hq' : x^4 ≤ (21/80:ℝ)^2*x^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hq (sq_nonneg x)]
  have h := Real.cos_bound (by rw [abs_of_nonneg hn]; linarith : |x| ≤ 1)
  rw [abs_of_nonneg hn,abs_le] at h
  constructor <;> linarith [sq_nonneg x]

lemma angle_bonus {x u r : ℝ} (hn : 0 ≤ x) (hx : x ≤ π/12)
    (hr : 1 ≤ r) (h : 1-2*u ≤ r*cos x) :
    1 + 4*(12/25*x^2-2*u) ≤ r^4 := by
  have h₁ := (cos_small hn hx).2
  have h₂ : r-1 ≥ 12/25*x^2-2*u := by
    linarith only [h,h₁,mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr (Real.cos_le_one x))]
  have h₃ : 4*(r-1)+1 ≤ r^4 := by
    nlinarith only [mul_nonneg (sq_nonneg (r-1))
      (show 0 ≤ r^2+2*r+3 by nlinarith)]
  linarith

def theta : ℝ := π/12
def start : ℝ := 13*theta/16
def mid : ℝ := (theta+start)/2

lemma mid_value : (2:ℝ)/75 ≤ 12/25*mid^2 := by
  have h : (29:ℝ)*(157/50)/384 ≤ mid := by
    unfold mid start theta
    linarith [Real.pi_gt_d2]
  nlinarith

def bonus (u x : ℝ) : ℝ := 4*((12/25)*(2*mid*x-mid^2)-2*u)

lemma bonus_area (u : ℝ) :
    theta*(3/4)*(2/75-2*u) ≤ ∫ x in start..theta, bonus u x := by
  let F := fun x => 4*((12/25)*(mid*x^2-mid^2*x)-2*u*x)
  have hd (x : ℝ) : HasDerivAt F (bonus u x) x := by
    have d := hasDerivAt_id' x
    convert (((((d.pow 2).const_mul mid).sub (d.const_mul (mid^2))).const_mul (12/25)).sub
      (d.const_mul (2*u))).const_mul 4 using 1
    all_goals first | rfl | (unfold bonus; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((show Continuous (bonus u) by unfold bonus; fun_prop).intervalIntegrable _ _)]
  have eq : F theta-F start = theta*(3/4)*(12/25*mid^2-2*u) := by
    unfold F mid start
    ring
  rw [eq]
  refine mul_le_mul_of_nonneg_left (sub_le_sub ?_ le_rfl) ?_
  · exact mid_value
  · unfold theta; positivity

theorem radial_integral {r : ℝ → ℝ} {u : ℝ} (hc : Continuous r)
    (hr : ∀ x ∈ Icc (0:ℝ) theta, 1 ≤ r x)
    (hk : ∀ x ∈ Icc (0:ℝ) theta, 1-2*u ≤ r x*cos x) :
    theta*(1+3/4*(2/75-2*u)) ≤ ∫ x in (0:ℝ)..theta, r x ^ 4 := by
  have ht : 0 < theta := by unfold theta; positivity
  have ha : 0 ≤ start := by unfold start; positivity
  have hb : start ≤ theta := by unfold start; linarith
  have hd : Continuous (fun x => r x ^ 4) := by fun_prop
  have he : (∫ _x in (0:ℝ)..start, (1:ℝ)) ≤ ∫ x in (0:ℝ)..start, r x ^ 4 := by
    apply intervalIntegral.integral_mono_on ha intervalIntegrable_const (hd.intervalIntegrable _ _)
    intro t h
    exact one_le_pow₀ (hr t ⟨h.1,h.2.trans hb⟩)
  have hbonus : Continuous (bonus u) := by unfold bonus; fun_prop
  have hf : (∫ x in start..theta, (1:ℝ) + bonus u x) ≤ ∫ x in start..theta, r x ^ 4 := by
    apply intervalIntegral.integral_mono_on hb
      ((continuous_const.add hbonus).intervalIntegrable _ _) (hd.intervalIntegrable _ _)
    intro x h
    have h' : x ∈ Icc (0:ℝ) theta := ⟨ha.trans h.1,h.2⟩
    refine le_trans ?_ (angle_bonus h'.1 h'.2 (hr x h') (hk x h'))
    simp only [Pi.add_apply,bonus]
    linarith [sq_nonneg (x-mid)]
  rw [intervalIntegral.integral_const,smul_eq_mul] at he
  rw [intervalIntegral.integral_add intervalIntegrable_const (hbonus.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul] at hf
  rw [← intervalIntegral.integral_add_adjacent_intervals (hd.intervalIntegrable 0 start)
    (hd.intervalIntegrable start theta)]
  linarith only [he,hf,bonus_area u]

#print axioms angle_bonus
#print axioms radial_integral
end FourSection
