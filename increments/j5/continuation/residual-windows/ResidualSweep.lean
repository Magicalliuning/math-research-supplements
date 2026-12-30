import ResidualOpt

/-! Joint endpoint theorem for the elementary conditional bounds.
The same nonnegative pair of trace weights is held fixed along a
ratio interval. Its objective is convex, so the exact model threshold
on any closed interval is the larger of its two endpoint thresholds. -/
noncomputable section
namespace Qutrit.Residual

def pay (g b c : ℝ) :=
  (4+g^2+1/g^2)*c^2 + 2*(4+2*g+4*g^2+g^3+1/g)*b*c +
    2*(1+4*g+g^2)*b^2

def cap (g k : ℝ) := Safe (alpha g) (beta g) (gamma g) (2*g^2*k)

theorem cost_pay {g : ℝ} (hg : 0 < g) (b c : ℝ) :
    cost g b c = g^2 * pay g b c := by
  unfold cost quadratic alpha beta gamma pay
  field_simp
  ring

theorem pay_iff {g : ℝ} (hg : 0 < g) (k : ℝ) :
    cap g k ↔ ∀ b c, 0 ≤ b → 0 ≤ c → pay g b c ≤ 2*k*(b+c)^2 := by
  rw [cap,safe_iff]
  have h (b c : ℝ) :
      quadratic (alpha g) (beta g) (gamma g) b c ≤ 2*g^2*k*(b+c)^2 ↔
        pay g b c ≤ 2*k*(b+c)^2 := by
    change cost g b c ≤ _ ↔ _
    rw [cost_pay hg,show 2*g^2*k*(b+c)^2 = g^2*(2*k*(b+c)^2) by ring]
    exact mul_le_mul_iff_right₀ (sq_pos_of_pos hg)
  simp_rw [h]

theorem recip_chord {l t u : ℝ} (hl : 0 < l) (hlt : l ≤ t) (htu : t ≤ u) :
    (u-l)*(1/t) ≤ (u-t)*(1/l)+(t-l)*(1/u) ∧
    (u-l)*(1/t^2) ≤ (u-t)*(1/l^2)+(t-l)*(1/u^2) := by
  have ht := hl.trans_le hlt
  have hu := ht.trans_le htu
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr hlt) (sub_nonneg.mpr htu))
    (sub_nonneg.mpr (hlt.trans htu))
  constructor
  · field_simp
    linarith only [h]
  · field_simp
    linarith only [mul_nonneg h (show 0 ≤ l*t+l*u+t*u by positivity)]

theorem pay_chord {l t u b c : ℝ} (hl : 0 < l) (hlt : l ≤ t) (htu : t ≤ u)
    (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (u-l)*pay t b c ≤ (u-t)*pay l b c + (t-l)*pay u b c := by
  have ht := hl.trans_le hlt
  have hu := ht.trans_le htu
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr hlt) (sub_nonneg.mpr htu))
    (sub_nonneg.mpr (hlt.trans htu))
  obtain ⟨h₁,h₂⟩ := recip_chord hl hlt htu
  have h₃ := mul_nonneg h
    (show 0 ≤ c^2+2*b*c*(4+l+t+u)+2*b^2 by positivity)
  unfold pay
  linear_combination mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 2*b*c by positivity) +
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg c) + h₃

theorem interval_cap {l t u k : ℝ} (hl : 0 < l) (hlt : l ≤ t) (htu : t ≤ u)
    (h : cap l k) (h' : cap u k) : cap t k := by
  rcases (hlt.trans htu).eq_or_lt with he|he
  · rwa [le_antisymm hlt (htu.trans he.ge)] at h
  have ht := hl.trans_le hlt
  have hu := ht.trans_le htu
  apply (pay_iff ht k).mpr
  intro b c hb hc
  have h₁ := mul_le_mul_of_nonneg_left ((pay_iff hl k).mp h b c hb hc)
    (sub_nonneg.mpr htu)
  have h₂ := mul_le_mul_of_nonneg_left ((pay_iff hu k).mp h' b c hb hc)
    (sub_nonneg.mpr hlt)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr he)
  linarith only [pay_chord hl hlt htu hb hc,h₁,h₂]

theorem endpoint_bound {l t u k : ℝ} (hl : 0 < l) (hlt : l ≤ t) (htu : t ≤ u)
    (ht : t^2 ≤ 2) (h : cap l k) (h' : cap u k) : ModelBound t k :=
  (model_iff (hl.trans_le hlt) ht k).mpr (interval_cap hl hlt htu h h')

theorem interval_exact {l u k : ℝ} (hl : 0 < l) (hlu : l ≤ u) (hu : u^2 ≤ 2) :
    (∀ t, l ≤ t → t ≤ u → ModelBound t k) ↔ max (optimum l) (optimum u) ≤ k := by
  have h₁ := (pow_le_pow_left₀ hl.le hlu 2).trans hu
  have h₂ := hl.trans_le hlu
  rw [max_le_iff,← optimal_iff hl h₁ k,← optimal_iff h₂ hu k]
  constructor
  · exact fun h => ⟨h l le_rfl hlu,h u hlu le_rfl⟩
  · rintro ⟨h,h'⟩ t hlt htu
    have ht := (pow_le_pow_left₀ (hl.le.trans hlt) htu 2).trans hu
    exact endpoint_bound hl hlt htu ht ((model_iff hl h₁ k).mp h)
      ((model_iff h₂ hu k).mp h')

#print axioms pay_iff
#print axioms recip_chord
#print axioms pay_chord
#print axioms interval_cap
#print axioms interval_exact
end Qutrit.Residual
