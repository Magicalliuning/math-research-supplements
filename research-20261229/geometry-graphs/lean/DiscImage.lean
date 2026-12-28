import DiscZone

/-! A local ball in the image, by minimization of the fixed point
residual. No topological degree or boundary regularity is assumed. -/
noncomputable section
open MeasureTheory Set Metric
open scoped ComplexConjugate
namespace AreaChart.Disc

def ripple (a : ℂ) (n : ℕ) (z : ℂ) := conj (mono a n z)

variable {a : ℂ} {q n : ℕ} {ε c B : ℝ} {x y : ℂ}

lemma ripple_lip (hb : ‖a‖ * n ≤ B) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖ripple a n x - ripple a n y‖ ≤ B * ‖x-y‖ := by
  simp only [ripple,mono,←map_sub,←mul_sub,Complex.norm_conj,norm_mul]
  have hm := mul_le_mul_of_nonneg_left (diff_power n hx hy) (norm_nonneg a)
  rw [←mul_assoc] at hm
  exact hm.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

lemma ripple_error (a : ℂ) (n : ℕ) {t u : ℝ}
    (ht : 0 ≤ t) (hu : 0 ≤ u) (htu : t+u=1) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖mix t u (chart (mono a n) x) (chart (mono a n) y) -
        chart (mono a n) (mix t u x y)‖ ≤ ‖a‖ * pairs n * variance t u x y := by
  have h :
      mix t u (chart (mono a n) x) (chart (mono a n) y) -
        chart (mono a n) (mix t u x y) =
       conj (conj a * (mix t u (x^n) (y^n) - (mix t u x y)^n)) := by
    simp only [mix,chart,mono,Complex.real_smul,map_mul,map_sub,map_add,Complex.conj_ofReal,
      map_pow,starRingEnd_self_apply]
    ring
  rw [h,Complex.norm_conj,norm_mul,Complex.norm_conj,mul_assoc]
  exact mul_le_mul_of_nonneg_left (power_error n ht hu htu hx hy) (norm_nonneg a)

lemma fixed_ball {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (G : ℂ → ℂ) (hc : Continuous G)
    (hi : MapsTo G (closedBall z r) (closedBall z r)) (hb : B < 1)
    (hl : ∀ v ∈ closedBall z r, ∀ w ∈ closedBall z r, ‖G v-G w‖ ≤ B*‖v-w‖) :
    ∃ v ∈ closedBall z r, G v = v := by
  obtain ⟨v,hv,hm⟩ := (isCompact_closedBall z r).exists_isMinOn
    ⟨z,mem_closedBall_self hr⟩ (show Continuous (fun w => ‖G w-w‖) by fun_prop).continuousOn
  refine ⟨v,hv,?_⟩
  by_contra hn
  have h1 : ‖G v-v‖ ≤ ‖G (G v)-G v‖ := hm (hi hv)
  have h2 := hl (G v) (hi hv) v hv
  nlinarith [norm_sub_pos_iff.mpr hn]

theorem local_ball (hb : ‖a‖ * n ≤ B) (hb' : B < 1)
    {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (hD : closedBall z r ⊆ zone q ε) :
    closedBall (chart (mono a n) z) ((1-B)*r) ⊆ chart (mono a n) '' zone q ε := by
  intro p hp
  let G := fun v => p - ripple a n v
  have hB : 0 ≤ B := le_trans (by positivity) hb
  have hl (v) (hv : v ∈ closedBall z r) (w) (hw : w ∈ closedBall z r) :
      ‖G v-G w‖ ≤ B*‖v-w‖ := by
    change ‖p-ripple a n v-(p-ripple a n w)‖ ≤ _
    rw [sub_sub_sub_cancel_left,norm_sub_rev]
    exact ripple_lip hb (hD hv).1 (hD hw).1
  have hi : MapsTo G (closedBall z r) (closedBall z r) := by
    intro v hv
    have hz : z ∈ closedBall z r := mem_closedBall_self hr
    have ht := hl v hv z hz
    rw [mem_closedBall,dist_eq_norm] at hp hv ⊢
    have he : G z-z = p-chart (mono a n) z := by
      change p - ripple a n z - z = p - (z + ripple a n z)
      abel
    have hh := norm_add_le (G v-G z) (G z-z)
    rw [sub_add_sub_cancel,he] at hh
    nlinarith [mul_le_mul_of_nonneg_left hv hB]
  have hc : Continuous G := by unfold G ripple mono; fun_prop
  obtain ⟨v,hv,hg⟩ := fixed_ball hr G hc hi hb' hl
  refine ⟨v,hD hv,?_⟩
  change p - ripple a n v = v at hg
  exact (sub_eq_iff_eq_add.mp hg).symm

theorem image_convex (hc : Curvature q ε c) (hb : ‖a‖ * n ≤ B) (hb' : B < 1)
    (hr : ‖a‖ * pairs n ≤ (1-B)*c) : Convex ℝ (chart (mono a n) '' zone q ε) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ t u ht hu htu
  have hvar := var_nonneg ht hu x y
  apply local_ball hb hb' (mul_nonneg hc.co hvar) (chord hc ht hu htu hx hy)
  rw [mem_closedBall,dist_eq_norm,←mul_assoc]
  exact (ripple_error a n ht hu htu hx.1 hy.1).trans (mul_le_mul_of_nonneg_right hr hvar)

theorem image_body (e : Coordinates) (hc : Curvature q ε c)
    (hb : ‖a‖ * n ≤ B) (hb' : B < 1)
    (hr : ‖a‖ * pairs n ≤ (1-B)*c) :
    OMA.S_finance_convex_body_complete_mixability.IsConvexBody
      (e '' (chart (mono a n) '' zone q ε)) := by
  have hf : Continuous (chart (mono a n)) := by unfold chart mono; fun_prop
  have hx := local_ball hb hb' (by norm_num : (0:ℝ) ≤ 1/2) (inner q hc.lower hc.upper)
  have hi : (interior (chart (mono a n) '' zone q ε)).Nonempty := by
    refine ⟨_,mem_interior_iff_mem_nhds.mpr ?_⟩
    exact Filter.mem_of_superset (closedBall_mem_nhds _ (by nlinarith : 0 < (1-B)*(1/2))) hx
  refine ⟨((compact q ε).image hf).image e.continuous,?_,?_⟩
  · exact (image_convex hc hb hb' hr).linear_image e.toLinearEquiv.toLinearMap
  · rw [← e.toHomeomorph.image_interior]
    exact hi.image e

#print axioms local_ball
#print axioms image_convex
#print axioms image_body
end AreaChart.Disc
