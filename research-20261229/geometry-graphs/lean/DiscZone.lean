import DiscBounds

/-! A noncircular parameter domain. Strong convexity is quantified by
an actual inscribed disk along each chord. -/
noncomputable section
open MeasureTheory Set Metric
namespace AreaChart.Disc

def potential (q : ℕ) (ε : ℝ) (x : ℂ) := ‖x‖^2 - ε * (x^q).re

def zone (q : ℕ) (ε : ℝ) : Set ℂ :=
  {x | ‖x‖ ≤ 1 ∧ potential q ε x ≤ 1-ε}

variable {q : ℕ} {ε t u c : ℝ} {x y : ℂ}

lemma compact (q : ℕ) (ε : ℝ) : IsCompact (zone q ε) := by
  have hp : IsClosed {z : ℂ | potential q ε z ≤ 1-ε} :=
    isClosed_le (by unfold potential; fun_prop) continuous_const
  simpa only [zone,Metric.closedBall,dist_zero_right,Set.inter_setOf_eq] using
    (isCompact_closedBall (0:ℂ) 1).inter_right hp

lemma stays {r : ℂ} (hr : Complex.normSq r = 1) (hq : r^q = 1)
    (hx : x ∈ zone q ε) : r*x ∈ zone q ε := by
  have h : ‖r‖ = 1 := by nlinarith [Complex.sq_norm r,norm_nonneg r]
  simpa only [zone,mem_setOf_eq,potential,mul_pow,hq,one_mul,norm_mul,h] using hx

lemma inner (q : ℕ) (he : 0 ≤ ε) (he' : ε ≤ 1/4) :
    closedBall 0 (1/2) ⊆ zone q ε := by
  intro z hz
  rw [mem_closedBall, dist_zero_right] at hz
  have h : ‖z‖ ≤ 1 := by linarith
  have h₁ : -(z^q).re ≤ 1 :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (power_le q h))
  refine ⟨h,?_⟩
  unfold potential
  nlinarith [norm_nonneg z,mul_le_mul_of_nonneg_left h₁ he]

lemma wiggle (q : ℕ) (he : 0 ≤ ε) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    potential q ε x - potential q ε y ≤ (2+ε*q)*‖x-y‖ := by
  have hu : ‖x‖ - ‖y‖ ≤ ‖x-y‖ := norm_sub_norm_le _ _
  have hv : (y^q).re - (x^q).re ≤ q*‖x-y‖ := by
    rw [←Complex.sub_re]
    apply (Complex.re_le_norm _).trans
    rw [norm_sub_rev]
    exact diff_power q hx hy
  unfold potential
  nlinarith [mul_le_mul_of_nonneg_left hv he,
    mul_le_mul_of_nonneg_right hu (add_nonneg (norm_nonneg x) (norm_nonneg y)),
    mul_le_mul_of_nonneg_right (add_le_add hx hy) (norm_nonneg (x-y))]

theorem zone_error (he : 0 ≤ ε) (ht : 0 ≤ t) (hu : 0 ≤ u) (htu : t+u=1)
    (hx : x ∈ zone q ε) (hy : y ∈ zone q ε) :
    potential q ε (mix t u x y) + (1-ε*pairs q)*variance t u x y ≤ 1-ε := by
  have hm : t*(x^q).re + u*(y^q).re - ((mix t u x y)^q).re ≤
      pairs q * variance t u x y := by
    simpa only [mix,Complex.sub_re,Complex.add_re,Complex.real_smul_re] using
      (Complex.re_le_norm _).trans (power_error q ht hu htu hx.1 hy.1)
  have h₁ := mul_le_mul_of_nonneg_left hx.2 ht
  have h₂ := mul_le_mul_of_nonneg_left hy.2 hu
  unfold potential at *
  nlinarith [variance_eq htu x y,mul_le_mul_of_nonneg_left hm he,
    congrArg (fun s => s*(1-ε)) htu]

structure Curvature (q : ℕ) (ε c : ℝ) : Prop where
  lower : 0 ≤ ε
  upper : ε ≤ 1/4
  co : 0 ≤ c
  small : 2*c ≤ 1
  room : (2+ε*q)*c ≤ 1-ε*pairs q

theorem chord (hc : Curvature q ε c) (ht : 0 ≤ t) (hu : 0 ≤ u) (htu : t+u=1)
    (hx : x ∈ zone q ε) (hy : y ∈ zone q ε) :
    closedBall (mix t u x y) (c*variance t u x y) ⊆ zone q ε := by
  intro z hz
  rw [mem_closedBall,dist_eq_norm] at hz
  have hv := var_nonneg ht hu x y
  have hm := mix_le ht hu htu hx.1 hy.1
  have h1 : ‖z‖ ≤ 1 := by
    nlinarith [norm_sub_norm_le z (mix t u x y),variance_le ht hu htu hx.1 hy.1,
      sq_nonneg (1 - ‖mix t u x y‖),mul_le_mul_of_nonneg_right hc.small hv]
  refine ⟨h1,?_⟩
  have he := hc.lower
  have hill := wiggle q he h1 hm
  have h2 := mul_le_mul_of_nonneg_left hz (by positivity : (0:ℝ) ≤ 2+ε*q)
  have h3 := mul_le_mul_of_nonneg_right hc.room hv
  linarith [zone_error he ht hu htu hx hy]

#print axioms zone_error
#print axioms chord
end AreaChart.Disc
