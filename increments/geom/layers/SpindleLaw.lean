import SymmetricFamilies

/-!
# The auxiliary law for a two-sided power profile

Project two simplex coordinates to their sum u. Its beta law has
mean 2/(m+1). Given u, sample a uniform point of the interval
[-a u, b u]. The resulting height has density proportional to the
(m-1)-st power of the tent profile. The joint law keeps the extra
coordinate u for a lower bound on the section radius.
-/

noncomputable section
open MeasureTheory Set Filter Topology SimplexCone
open OMA.S_finance_convex_body_complete_mixability
open scoped ENNReal

namespace Wang
namespace AsymmetricBicone

/-! ## Section 1: Asymmetric Bicone and Spindle Profiles and Convex Body Geometry -/

/-- Asymmetric tent profile `r(t) = min (1 + t / a) (1 - t / b)` on `[-a, b]`. -/
def biconeProfile (a b t : ℝ) : ℝ := min (1 + t / a) (1 - t / b)

/-- Concave power spindle profile `r(t)^α` for `α ∈ (0, 1]`. -/
def spindleProfile (a b α t : ℝ) : ℝ := (biconeProfile a b t) ^ α

/-- Asymmetric concave power spindle over a base `B ⊆ E`. -/
def spindle {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b α : ℝ) (B : Set E) : Set (ℝ × E) :=
  band (Icc (-a) b) B (spindleProfile a b α) (fun _ => 0)

/-- Asymmetric bicone (double cone / double pyramid) over a base `B ⊆ E`. -/
def bicone {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (B : Set E) : Set (ℝ × E) :=
  band (Icc (-a) b) B (biconeProfile a b) (fun _ => 0)

lemma biconeProfile_cont (a b : ℝ) : Continuous (biconeProfile a b) := by
  unfold biconeProfile; fun_prop

lemma spindleProfile_cont (a b : ℝ) {α : ℝ} (hα : 0 < α) :
    Continuous (spindleProfile a b α) :=
  (biconeProfile_cont a b).rpow_const fun _ => Or.inr hα.le

lemma biconeProfile_eq_left {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ≤ 0) :
    biconeProfile a b t = 1 + t / a := by
  unfold biconeProfile
  apply min_eq_left
  have h1 : t / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht ha.le
  have h2 : 0 ≤ -t / b := div_nonneg (neg_nonneg.mpr ht) hb.le
  linarith [show -t / b = -(t / b) by ring]

lemma biconeProfile_eq_right {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    biconeProfile a b t = 1 - t / b := by
  unfold biconeProfile
  apply min_eq_right
  have h1 : 0 ≤ t / a := div_nonneg ht ha.le
  have h2 : 0 ≤ t / b := div_nonneg ht hb.le
  linarith

lemma biconeProfile_zero (a b : ℝ) : biconeProfile a b 0 = 1 := by
  simp [biconeProfile]

lemma spindleProfile_zero (a b α : ℝ) : spindleProfile a b α 0 = 1 := by
  simp [spindleProfile, biconeProfile_zero]

lemma biconeProfile_mem_Icc {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Icc (-a) b) :
    biconeProfile a b t ∈ Icc (0 : ℝ) 1 := by
  rcases le_total t 0 with hle | hge
  · rw [biconeProfile_eq_left ha hb hle]
    have h1 : -1 ≤ t / a := (le_div_iff₀ ha).mpr (by linarith [ht.1])
    have h2 : t / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle ha.le
    exact ⟨by linarith, by linarith⟩
  · rw [biconeProfile_eq_right ha hb hge]
    have h1 : t / b ≤ 1 := (div_le_one hb).mpr ht.2
    have h2 : 0 ≤ t / b := div_nonneg hge hb.le
    exact ⟨by linarith, by linarith⟩

lemma spindleProfile_mem_Icc {a b α t : ℝ} (ha : 0 < a) (hb : 0 < b) (hα : 0 < α)
    (ht : t ∈ Icc (-a) b) :
    spindleProfile a b α t ∈ Icc (0 : ℝ) 1 := by
  have hr := biconeProfile_mem_Icc ha hb ht
  exact ⟨Real.rpow_nonneg hr.1 α,
    (Real.rpow_le_rpow hr.1 hr.2 hα.le).trans (by simp)⟩

lemma biconeProfile_le_spindleProfile {a b α t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hα : α ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Icc (-a) b) :
    biconeProfile a b t ≤ spindleProfile a b α t := by
  have hr := biconeProfile_mem_Icc ha hb ht
  rcases eq_or_lt_of_le hr.1 with h0 | hpos
  · simp [spindleProfile, ← h0, Real.zero_rpow hα.1.ne']
  · calc biconeProfile a b t = (biconeProfile a b t) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (biconeProfile a b t) ^ α := Real.rpow_le_rpow_of_exponent_ge hpos hr.2 hα.2

lemma biconeProfile_lt_one_of_ne_zero {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ≠ 0) :
    biconeProfile a b t < 1 := by
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · rw [biconeProfile_eq_left ha hb hlt.le]
    have : t / a < 0 := div_neg_of_neg_of_pos hlt ha
    linarith
  · rw [biconeProfile_eq_right ha hb hgt.le]
    have : 0 < t / b := div_pos hgt hb
    linarith

lemma spindleProfile_lt_one_of_ne_zero {a b α t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hα : 0 < α) (ht : t ∈ Icc (-a) b) (hne : t ≠ 0) :
    spindleProfile a b α t < 1 :=
  Real.rpow_lt_one (biconeProfile_mem_Icc ha hb ht).1
    (biconeProfile_lt_one_of_ne_zero ha hb hne) hα

lemma biconeProfile_concave (a b : ℝ) :
    ConcaveOn ℝ (Icc (-a) b) (biconeProfile a b) := by
  refine ⟨convex_Icc (-a) b, fun x _ y _ p q hp hq hpq => ?_⟩
  simp only [smul_eq_mul, biconeProfile]
  apply le_min
  · have h1 : p * min (1 + x / a) (1 - x / b) ≤ p * (1 + x / a) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) hp
    have h2 : q * min (1 + y / a) (1 - y / b) ≤ q * (1 + y / a) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) hq
    have heq : p * (1 + x / a) + q * (1 + y / a) = 1 + (p * x + q * y) / a := by
      have : p * (1 + x / a) + q * (1 + y / a) = (p + q) + (p * x + q * y) / a := by ring
      rw [this, hpq]
    linarith
  · have h1 : p * min (1 + x / a) (1 - x / b) ≤ p * (1 - x / b) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hp
    have h2 : q * min (1 + y / a) (1 - y / b) ≤ q * (1 - y / b) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hq
    have heq : p * (1 - x / b) + q * (1 - y / b) = 1 - (p * x + q * y) / b := by
      have : p * (1 - x / b) + q * (1 - y / b) = (p + q) - (p * x + q * y) / b := by ring
      rw [this, hpq]
    linarith

lemma spindleProfile_concave {a b α : ℝ} (ha : 0 < a) (hb : 0 < b) (hα : α ∈ Ioc (0 : ℝ) 1) :
    ConcaveOn ℝ (Icc (-a) b) (spindleProfile a b α) := by
  refine ⟨convex_Icc (-a) b, fun x hx y hy p q hp hq hpq => ?_⟩
  have hrx : 0 ≤ biconeProfile a b x := (biconeProfile_mem_Icc ha hb hx).1
  have hry : 0 ≤ biconeProfile a b y := (biconeProfile_mem_Icc ha hb hy).1
  have h1 : p * (biconeProfile a b x) ^ α + q * (biconeProfile a b y) ^ α ≤
      (p * biconeProfile a b x + q * biconeProfile a b y) ^ α := by
    let M := p * biconeProfile a b x + q * biconeProfile a b y
    have hM_nn : 0 ≤ M := by positivity
    rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
    · have hpx0 : p * biconeProfile a b x = 0 := by nlinarith [mul_nonneg hp hrx, mul_nonneg hq hry]
      have hqy0 : q * biconeProfile a b y = 0 := by nlinarith [mul_nonneg hp hrx, mul_nonneg hq hry]
      have ht1 : p * (biconeProfile a b x) ^ α = 0 := by
        rcases mul_eq_zero.mp hpx0 with rfl | h0
        · simp
        · simp [h0, Real.zero_rpow hα.1.ne']
      have ht2 : q * (biconeProfile a b y) ^ α = 0 := by
        rcases mul_eq_zero.mp hqy0 with rfl | h0
        · simp
        · simp [h0, Real.zero_rpow hα.1.ne']
      rw [ht1, ht2, add_zero]
      exact Real.rpow_nonneg hM_nn α
    · have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
      have hgm_x := Real.geom_mean_le_arith_mean2_weighted (p₁ := biconeProfile a b x / M) (p₂ := 1)
        hα.1.le h1α (div_nonneg hrx hM_pos.le) zero_le_one (by ring)
      have hgm_y := Real.geom_mean_le_arith_mean2_weighted (p₁ := biconeProfile a b y / M) (p₂ := 1)
        hα.1.le h1α (div_nonneg hry hM_pos.le) zero_le_one (by ring)
      rw [Real.one_rpow, mul_one, mul_one] at hgm_x hgm_y
      have hsum : p * (biconeProfile a b x / M) ^ α + q * (biconeProfile a b y / M) ^ α ≤ 1 := by
        calc p * (biconeProfile a b x / M) ^ α + q * (biconeProfile a b y / M) ^ α
            ≤ p * (α * (biconeProfile a b x / M) + (1 - α)) +
              q * (α * (biconeProfile a b y / M) + (1 - α)) :=
              add_le_add (mul_le_mul_of_nonneg_left hgm_x hp) (mul_le_mul_of_nonneg_left hgm_y hq)
          _ = α * (M / M) + (1 - α) * (p + q) := by dsimp only [M]; ring
          _ = 1 := by rw [div_self hM_pos.ne', hpq]; ring
      rw [Real.div_rpow hrx hM_pos.le, Real.div_rpow hry hM_pos.le] at hsum
      have hMα : 0 < M ^ α := Real.rpow_pos_of_pos hM_pos α
      have hmul := mul_le_mul_of_nonneg_right hsum hMα.le
      have hrew : (p * ((biconeProfile a b x) ^ α / M ^ α) + q * ((biconeProfile a b y) ^ α / M ^ α)) * M ^ α =
          p * (biconeProfile a b x) ^ α + q * (biconeProfile a b y) ^ α := by
        field_simp [hMα.ne']
      linarith
  have h2 : p * biconeProfile a b x + q * biconeProfile a b y ≤
      biconeProfile a b (p * x + q * y) :=
    (biconeProfile_concave a b).2 hx hy hp hq hpq
  exact h1.trans (Real.rpow_le_rpow (by positivity) h2 hα.1.le)

lemma bicone_eq_spindle_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (B : Set E) :
    bicone a b B = spindle a b 1 B := by
  ext ⟨t, x⟩
  simp only [bicone, spindle, band, mem_image, mem_prod, stretch]
  constructor <;> rintro ⟨⟨s, y⟩, ⟨hs, hy⟩, h⟩
  · refine ⟨⟨s, y⟩, ⟨hs, hy⟩, ?_⟩
    simpa only [spindleProfile, Real.rpow_one] using h
  · refine ⟨⟨s, y⟩, ⟨hs, hy⟩, ?_⟩
    simpa only [spindleProfile, Real.rpow_one] using h

lemma spindle_body {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b α : ℝ} (ha : 0 < a) (hb : 0 < b) (hα : α ∈ Ioc (0 : ℝ) 1)
    {B : Set E} (hB : Body B) (h0B : (0 : E) ∈ B) :
    Body (spindle a b α B) := by
  let r := spindleProfile a b α
  have hr_cont : Continuous r := spindleProfile_cont a b hα.1
  have hr_conc : ConcaveOn ℝ (Icc (-a) b) r := spindleProfile_concave ha hb hα
  have hr_nn : ∀ t ∈ Icc (-a) b, 0 ≤ r t := fun t ht => (spindleProfile_mem_Icc ha hb hα.1 ht).1
  refine ⟨(isCompact_Icc.prod hB.1).image (stretch_cont hr_cont continuous_const), ?_, ?_⟩
  · -- Convexity
    rintro ⟨t₁, y₁⟩ h₁ ⟨t₂, y₂⟩ h₂ p q hp hq hpq
    obtain ⟨⟨s₁, x₁⟩, ⟨hs₁, hx₁⟩, he₁⟩ := h₁
    obtain ⟨⟨s₂, x₂⟩, ⟨hs₂, hx₂⟩, he₂⟩ := h₂
    simp only [stretch, zero_add, Prod.mk.injEq] at he₁ he₂
    rcases he₁ with ⟨rfl, rfl⟩
    rcases he₂ with ⟨rfl, rfl⟩
    let t := p * s₁ + q * s₂
    have ht : t ∈ Icc (-a) b := (convex_Icc (-a) b) hs₁ hs₂ hp hq hpq
    have hconc : p * r s₁ + q * r s₂ ≤ r t := hr_conc.2 hs₁ hs₂ hp hq hpq
    have hrt_nn : 0 ≤ r t := hr_nn t ht
    change (t, p • (r s₁ • x₁) + q • (r s₂ • x₂)) ∈ spindle a b α B
    by_cases hrt0 : r t = 0
    · have hpr1 : p * r s₁ = 0 := by nlinarith [mul_nonneg hp (hr_nn s₁ hs₁), mul_nonneg hq (hr_nn s₂ hs₂)]
      have hqr2 : q * r s₂ = 0 := by nlinarith [mul_nonneg hp (hr_nn s₁ hs₁), mul_nonneg hq (hr_nn s₂ hs₂)]
      refine ⟨(t, 0), ⟨ht, h0B⟩, ?_⟩
      simp only [stretch, zero_add, smul_zero, Prod.mk.injEq, true_and]
      rw [smul_smul, smul_smul, hpr1, hqr2, zero_smul, zero_smul, add_zero]
    · have hrt_pos : 0 < r t := lt_of_le_of_ne hrt_nn (Ne.symm hrt0)
      let c₁ := p * r s₁ / r t
      let c₂ := q * r s₂ / r t
      let c₀ := 1 - c₁ - c₂
      have hc₁ : 0 ≤ c₁ := div_nonneg (mul_nonneg hp (hr_nn s₁ hs₁)) hrt_pos.le
      have hc₂ : 0 ≤ c₂ := div_nonneg (mul_nonneg hq (hr_nn s₂ hs₂)) hrt_pos.le
      have hc12 : c₁ + c₂ ≤ 1 := by
        dsimp only [c₁, c₂]; rw [← add_div, div_le_one hrt_pos]; exact hconc
      have hc₀ : 0 ≤ c₀ := by linarith
      have hx_mem : c₁ • x₁ + c₂ • x₂ ∈ B := by
        have h12 : 0 = c₁ + c₂ ∨ 0 < c₁ + c₂ := eq_or_lt_of_le (add_nonneg hc₁ hc₂)
        rcases h12 with h0 | hpos
        · have hc10 : c₁ = 0 := by linarith
          have hc20 : c₂ = 0 := by linarith
          simpa [hc10, hc20] using h0B
        · let y := (c₁ / (c₁ + c₂)) • x₁ + (c₂ / (c₁ + c₂)) • x₂
          have hyB : y ∈ B := hB.2.1 hx₁ hx₂ (div_nonneg hc₁ hpos.le) (div_nonneg hc₂ hpos.le)
            (by rw [← add_div, div_self hpos.ne'])
          have hcomb : (c₁ + c₂) • y + c₀ • (0 : E) ∈ B :=
            hB.2.1 hyB h0B hpos.le hc₀ (by dsimp only [c₀]; ring)
          have heq : (c₁ + c₂) • y + c₀ • (0 : E) = c₁ • x₁ + c₂ • x₂ := by
            simp only [y, smul_zero, add_zero, smul_add, smul_smul,
              mul_div_cancel₀ _ hpos.ne']
          rwa [heq] at hcomb
      refine ⟨(t, c₁ • x₁ + c₂ • x₂), ⟨ht, hx_mem⟩, ?_⟩
      simp only [stretch, zero_add, Prod.mk.injEq, true_and, smul_add, smul_smul]
      have h1 : r t * c₁ = p * r s₁ := mul_div_cancel₀ _ hrt_pos.ne'
      have h2 : r t * c₂ = q * r s₂ := mul_div_cancel₀ _ hrt_pos.ne'
      change (r t * c₁) • x₁ + (r t * c₂) • x₂ = (p * r s₁) • x₁ + (q * r s₂) • x₂
      rw [h1, h2]
  · -- Nonempty interior
    obtain ⟨x₀, hx₀⟩ := hB.2.2
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
    have hr0 : (1 / 2 : ℝ) < r 0 := by
      change (1 / 2 : ℝ) < spindleProfile a b α 0
      rw [spindleProfile_zero]; norm_num
    have hnhds : ∀ᶠ t in 𝓝 (0 : ℝ), (1 / 2 : ℝ) < r t :=
      (hr_cont.continuousAt.eventually (Ioi_mem_nhds hr0))
    obtain ⟨ε₁, hε₁, hε₁_ball⟩ := Metric.eventually_nhds_iff.mp hnhds
    let ε := min (min a b) ε₁
    have hε : 0 < ε := lt_min (lt_min ha hb) hε₁
    refine ⟨(0, (1 / 2 : ℝ) • x₀), mem_interior.mpr ⟨Ioo (-ε) ε ×ˢ Metric.ball ((1 / 2 : ℝ) • x₀) (δ / 2),
      ?_, isOpen_Ioo.prod Metric.isOpen_ball, ⟨⟨by linarith, hε⟩, Metric.mem_ball_self (by positivity)⟩⟩⟩
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    have ht_ab : t ∈ Icc (-a) b := by
      have hae : ε ≤ a := (min_le_left _ _).trans (min_le_left _ _)
      have hbe : ε ≤ b := (min_le_left _ _).trans (min_le_right _ _)
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hrt_gt : (1 / 2 : ℝ) < r t := by
      apply hε₁_ball
      rw [Real.dist_eq, sub_zero, abs_lt]
      have hε1 : ε ≤ ε₁ := min_le_right _ _
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hrt_pos : 0 < r t := by linarith
    have hrt_le : r t ≤ 1 := (spindleProfile_mem_Icc ha hb hα.1 ht_ab).2
    let x := (r t)⁻¹ • y
    have hball_pt : (2 : ℝ) • y ∈ B := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
      have heq : (2 : ℝ) • y - x₀ = (2 : ℝ) • (y - (1 / 2 : ℝ) • x₀) := by
        rw [smul_sub, smul_smul]; norm_num
      rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    have hxB : x ∈ B := by
      have hcomb : (1 / (2 * r t)) • ((2 : ℝ) • y) + (1 - 1 / (2 * r t)) • (0 : E) ∈ B :=
        hB.2.1 hball_pt h0B (by positivity)
          (by
            have h2r : (1 : ℝ) ≤ 2 * r t := by linarith
            have : 1 / (2 * r t) ≤ 1 := (div_le_one (by positivity)).mpr h2r
            linarith)
          (by ring)
      have heq : (1 / (2 * r t)) • ((2 : ℝ) • y) + (1 - 1 / (2 * r t)) • (0 : E) = x := by
        simp only [x, smul_zero, add_zero, smul_smul]
        congr 1; field_simp
      rwa [heq] at hcomb
    refine ⟨(t, x), ⟨ht_ab, hxB⟩, ?_⟩
    simp only [stretch, zero_add, x, smul_smul]
    change (t, (r t * (r t)⁻¹) • y) = (t, y)
    rw [mul_inv_cancel₀ hrt_pos.ne', one_smul]

/-- Whenever `a ≠ b` and `B` is nontrivial (e.g., any convex body in dimension `≥ 1`),
the spindle `spindle a b α B` has NO center of central symmetry. -/
lemma spindle_asymmetric {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b α : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hα : 0 < α)
    {B : Set E} (hB : Body B) (h0B : (0 : E) ∈ B) (hnt : B.Nontrivial) :
    Asymmetric (spindle a b α B) := by
  rintro ⟨t₀, x₀⟩ hsym
  have hneg_mem : (-a, (0 : E)) ∈ spindle a b α B :=
    ⟨(-a, 0), ⟨left_mem_Icc.mpr (by linarith), h0B⟩, by simp [stretch]⟩
  have hpos_mem : (b, (0 : E)) ∈ spindle a b α B :=
    ⟨(b, 0), ⟨right_mem_Icc.mpr (by linarith), h0B⟩, by simp [stretch]⟩
  have h1 := hsym (-a, 0) hneg_mem
  have h2 := hsym (b, 0) hpos_mem
  obtain ⟨⟨s₁, _⟩, ⟨hs₁, _⟩, he₁⟩ := h1
  obtain ⟨⟨s₂, _⟩, ⟨hs₂, _⟩, he₂⟩ := h2
  simp only [stretch, Prod.mk_add_mk, Prod.mk_sub_mk, Prod.mk.injEq] at he₁ he₂
  have ht₀ : t₀ + t₀ = b - a := by linarith [hs₁.2, hs₂.1, he₁.1, he₂.1]
  have h2t_ne : t₀ + t₀ ≠ 0 := by rw [ht₀]; exact sub_ne_zero.mpr hab.symm
  have h2t_mem : t₀ + t₀ ∈ Icc (-a) b := ⟨by linarith, by linarith⟩
  let r := spindleProfile a b α (t₀ + t₀)
  have hr_lt : r < 1 := spindleProfile_lt_one_of_ne_zero ha hb hα h2t_mem h2t_ne
  have hr_nn : 0 ≤ r := (spindleProfile_mem_Icc ha hb hα h2t_mem).1
  -- Maximize pairwise distance on compact B ×ˢ B
  obtain ⟨p, hp, hmax⟩ := (hB.1.prod hB.1).exists_isMaxOn (hnt.nonempty.prod hnt.nonempty)
    (continuous_fst.sub continuous_snd).norm.continuousOn
  obtain ⟨u, hu, v, hv, huv⟩ := hnt
  have hM_pos : 0 < ‖p.1 - p.2‖ := by
    have h1 : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
    exact h1.trans_le (hmax (show (u, v) ∈ B ×ˢ B from ⟨hu, hv⟩))
  have hp1_mem : ((0 : ℝ), p.1) ∈ spindle a b α B :=
    ⟨(0, p.1), ⟨⟨by linarith, hb.le⟩, hp.1⟩, by simp [stretch, spindleProfile_zero]⟩
  have hp2_mem : ((0 : ℝ), p.2) ∈ spindle a b α B :=
    ⟨(0, p.2), ⟨⟨by linarith, hb.le⟩, hp.2⟩, by simp [stretch, spindleProfile_zero]⟩
  obtain ⟨⟨s₃, w₁⟩, ⟨_, hw₁⟩, he₃⟩ := hsym (0, p.1) hp1_mem
  obtain ⟨⟨s₄, w₂⟩, ⟨_, hw₂⟩, he₄⟩ := hsym (0, p.2) hp2_mem
  simp only [stretch, zero_add, Prod.mk_add_mk, Prod.mk_sub_mk, sub_zero, Prod.mk.injEq] at he₃ he₄
  have hs₃ : s₃ = t₀ + t₀ := he₃.1
  have hs₄ : s₄ = t₀ + t₀ := he₄.1
  have hw_diff : r • (w₂ - w₁) = p.1 - p.2 := by
    have hr1 : r • w₁ = x₀ + x₀ - p.1 := by dsimp only [r]; rw [← hs₃]; exact he₃.2
    have hr2 : r • w₂ = x₀ + x₀ - p.2 := by dsimp only [r]; rw [← hs₄]; exact he₄.2
    rw [smul_sub, hr2, hr1]; abel
  have hle : ‖p.1 - p.2‖ ≤ r * ‖p.1 - p.2‖ := calc
    ‖p.1 - p.2‖ = ‖r • (w₂ - w₁)‖ := by rw [hw_diff]
    _ = r * ‖w₂ - w₁‖ := by rw [norm_smul, Real.norm_of_nonneg hr_nn]
    _ ≤ r * ‖p.1 - p.2‖ := mul_le_mul_of_nonneg_left (hmax (show (w₂, w₁) ∈ B ×ˢ B from ⟨hw₂, hw₁⟩)) hr_nn
  nlinarith

/-! ## Section 2: Exact Pair-Sum Distribution `β₂(m)` on the Standard Simplex -/

/-- Density `m(m-1) u (1-u)^(m-2)` of the pair sum `x₀ + x₁` on `Δ (m + 1)`. -/
def beta2Dens (m : ℕ) (u : ℝ) : ℝ :=
  (m : ℝ) * ((m : ℝ) - 1) * u * (1 - u) ^ (m - 2)

/-- The `Beta(2, m - 1)` probability measure on `(0, 1)`. -/
def beta2 (m : ℕ) : Measure ℝ :=
  (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun u => ENNReal.ofReal (beta2Dens m u))

private lemma beta2Dens_cont (m : ℕ) : Continuous (beta2Dens m) := by
  unfold beta2Dens; fun_prop

private lemma beta2Dens_nn {m : ℕ} (hm : 2 ≤ m) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    0 ≤ beta2Dens m u := by
  unfold beta2Dens
  have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    linarith
  have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  have hu0 : 0 ≤ u := hu.1
  positivity

private lemma beta2_antideriv {m : ℕ} (hm : 2 ≤ m) (u : ℝ) :
    HasDerivAt (fun x : ℝ => 1 - (1 - x) ^ m - (m : ℝ) * x * (1 - x) ^ (m - 1))
      (beta2Dens m u) u := by
  have hm1 : 1 ≤ m := by omega
  have h0 : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
  have h1 : HasDerivAt (fun x : ℝ => (1 - x) ^ m) ((m : ℝ) * (1 - u) ^ (m - 1) * (-1)) u :=
    h0.pow m
  have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ (m - 1))
      (((m - 1 : ℕ) : ℝ) * (1 - u) ^ (m - 1 - 1) * (-1)) u :=
    h0.pow (m - 1)
  have h3 : HasDerivAt (fun x : ℝ => (m : ℝ) * x * (1 - x) ^ (m - 1))
      (((m : ℝ) * 1) * (1 - u) ^ (m - 1) +
        ((m : ℝ) * u) * (((m - 1 : ℕ) : ℝ) * (1 - u) ^ (m - 1 - 1) * (-1))) u :=
    ((hasDerivAt_id u).const_mul (m : ℝ)).mul h2
  have h4 := (h1.const_sub (1 : ℝ)).sub h3
  refine h4.congr_deriv ?_
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub hm1]; simp
  have hsub : m - 1 - 1 = m - 2 := by omega
  rw [hcast, hsub]
  unfold beta2Dens
  ring

private lemma beta2_integral_Icc {m : ℕ} (hm : 2 ≤ m) (c : ℝ) :
    (∫ u in (0 : ℝ)..c, beta2Dens m u) =
      1 - (1 - c) ^ m - (m : ℝ) * c * (1 - c) ^ (m - 1) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => beta2_antideriv hm u)
    ((beta2Dens_cont m).intervalIntegrable 0 c)
  rw [h]
  simp

lemma beta2_prob {m : ℕ} (hm : 2 ≤ m) : IsProbabilityMeasure (beta2 m) := by
  have hi : IntegrableOn (beta2Dens m) (Ioo 0 1) :=
    ((beta2Dens_cont m).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ioo 0 1)] beta2Dens m :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hu => beta2Dens_nn hm (Ioo_subset_Icc_self hu)
  constructor
  rw [beta2, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi hn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, beta2_integral_Icc hm 1]
  have hm0 : m ≠ 0 := by omega
  have hm1 : m - 1 ≠ 0 := by omega
  simp [zero_pow hm0, zero_pow hm1]

lemma beta2_ae (m : ℕ) : ∀ᵐ u ∂beta2 m, u ∈ Ioo (0 : ℝ) 1 :=
  (ae_restrict_mem measurableSet_Ioo).filter_mono
    (withDensity_absolutelyContinuous _ _).ae_le

lemma beta2_integral (m : ℕ) (f : ℝ → ℝ) :
    (∫ u, f u ∂beta2 m) = ∫ u in (0 : ℝ)..1, beta2Dens m u * f u := by
  rw [beta2, integral_withDensity_eq_integral_toReal_smul
    (beta2Dens_cont m).measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  by_cases hm : 2 ≤ m
  · simp [ENNReal.toReal_ofReal (beta2Dens_nn hm (Ioo_subset_Icc_self hu))]
  · have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl <;> simp [beta2Dens]

private lemma beta_real_Iic {k : ℕ} (hk : 0 < k) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    (beta k).real (Iic c) = 1 - (1 - c) ^ k := by
  have h1 : (beta k) (Iic c) = ENNReal.ofReal (∫ s in (0 : ℝ)..c, dens k s) := by
    rw [beta, withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    have hsub : Iic c ∩ Ioo (0 : ℝ) 1 = Ioc 0 c ∩ Ioo 0 1 := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
      constructor
      · rintro ⟨hx1, hx2, hx3⟩; exact ⟨⟨hx2, hx1⟩, hx2, hx3⟩
      · rintro ⟨⟨_, hx1⟩, hx2, hx3⟩; exact ⟨hx1, hx2, hx3⟩
    have hset : (Iic c ∩ Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] Ioc (0 : ℝ) c := by
      rw [hsub]
      rcases eq_or_lt_of_le hc.2 with rfl | hlt
      · have : (Ioc (0 : ℝ) 1 : Set ℝ) ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 :=
          inter_eq_right.mpr Ioo_subset_Ioc_self
        rw [this]; exact Ioo_ae_eq_Ioc
      · have : (Ioc (0 : ℝ) c : Set ℝ) ∩ Ioo (0 : ℝ) 1 = Ioc (0 : ℝ) c :=
          inter_eq_left.mpr fun x hx => ⟨hx.1, hx.2.trans_lt hlt⟩
        rw [this]; exact EventuallyEq.rfl
    rw [Measure.restrict_congr_set hset]
    have hi : IntegrableOn (dens k) (Ioc 0 c) :=
      ((dens_cont k).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 c)] dens k :=
      (ae_restrict_mem measurableSet_Ioc).mono fun x hx => dens_nn k (hx.2.trans hc.2)
    rw [← ofReal_integral_eq_lintegral_ofReal hi hn, ← intervalIntegral.integral_of_le hc.1]
  have hval : (∫ s in (0 : ℝ)..c, dens k s) = 1 - (1 - c) ^ k := by
    have hfull := tail_power hk 1 0
    have htail := tail_power hk 1 c
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      ((dens_cont k).intervalIntegrable 0 c (μ := volume))
      ((dens_cont k).intervalIntegrable c 1 (μ := volume))
    simp only [dens, sub_zero, one_pow] at hfull htail hadd ⊢
    linarith
  rw [Measure.real, h1, hval, ENNReal.toReal_ofReal]
  have hle1 : (1 - c) ^ k ≤ 1 ^ k := pow_le_pow_left₀ (sub_nonneg.mpr hc.2) (by linarith [hc.1]) k
  rw [one_pow] at hle1
  linarith

private lemma beta2_real_Iic {m : ℕ} (hm : 2 ≤ m) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    (beta2 m).real (Iic c) = 1 - (1 - c) ^ m - (m : ℝ) * c * (1 - c) ^ (m - 1) := by
  have h1 : (beta2 m) (Iic c) = ENNReal.ofReal (∫ u in (0 : ℝ)..c, beta2Dens m u) := by
    rw [beta2, withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    have hsub : Iic c ∩ Ioo (0 : ℝ) 1 = Ioc 0 c ∩ Ioo 0 1 := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
      constructor
      · rintro ⟨hx1, hx2, hx3⟩; exact ⟨⟨hx2, hx1⟩, hx2, hx3⟩
      · rintro ⟨⟨_, hx1⟩, hx2, hx3⟩; exact ⟨hx1, hx2, hx3⟩
    have hset : (Iic c ∩ Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] Ioc (0 : ℝ) c := by
      rw [hsub]
      rcases eq_or_lt_of_le hc.2 with rfl | hlt
      · have : (Ioc (0 : ℝ) 1 : Set ℝ) ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 :=
          inter_eq_right.mpr Ioo_subset_Ioc_self
        rw [this]; exact Ioo_ae_eq_Ioc
      · have : (Ioc (0 : ℝ) c : Set ℝ) ∩ Ioo (0 : ℝ) 1 = Ioc (0 : ℝ) c :=
          inter_eq_left.mpr fun x hx => ⟨hx.1, hx.2.trans_lt hlt⟩
        rw [this]; exact EventuallyEq.rfl
    rw [Measure.restrict_congr_set hset]
    have hi : IntegrableOn (beta2Dens m) (Ioc 0 c) :=
      ((beta2Dens_cont m).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 c)] beta2Dens m :=
      (ae_restrict_mem measurableSet_Ioc).mono fun x hx =>
        beta2Dens_nn hm ⟨hx.1.le, hx.2.trans hc.2⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hi hn, ← intervalIntegral.integral_of_le hc.1]
  rw [Measure.real, h1, beta2_integral_Icc hm c, ENNReal.toReal_ofReal]
  have hnn : 0 ≤ ∫ u in (0 : ℝ)..c, beta2Dens m u :=
    intervalIntegral.integral_nonneg hc.1 fun u hu =>
      beta2Dens_nn hm ⟨hu.1, hu.2.trans hc.2⟩
  rwa [beta2_integral_Icc hm c] at hnn

/-- Exact identification: the coordinate pair sum `x ↦ x 0 + x 1` on `Δ (m + 1)` has law
`beta2 m` (density `m(m-1) u (1 - u)^(m-2)` on `(0, 1)`). -/
theorem beta2_eq_pairSum {m : ℕ} (hm : 2 ≤ m) :
    (simple (m + 1)).map (fun x : Vec (m + 1) => x 0 + x 1) = beta2 m := by
  have hm_pos : 0 < m := by omega
  have hm1_pos : 0 < m - 1 := by omega
  have h_sm := simple_law hm
  have h_sm1 := simple_law (show 2 ≤ m + 1 by omega)
  have := h_sm.prob
  have := h_sm1.prob
  have := beta_prob hm_pos
  have := beta_prob hm1_pos
  have := beta2_prob hm
  let pairSum : Vec (m + 1) → ℝ := fun x => x 0 + x 1
  have hpair_meas : Measurable pairSum :=
    (measurable_pi_apply (0 : Fin (m + 1))).add (measurable_pi_apply (1 : Fin (m + 1)))
  let comb : ℝ × ℝ → ℝ := fun p => p.1 + (1 - p.1) * p.2
  have hcomb_meas : Measurable comb := by unfold comb; fun_prop
  -- Express pairSum on simple (m+1) as comb on (beta m).prod (beta (m-1))
  have hstep1 : (simple (m + 1)).map pairSum =
      ((beta m).prod (beta (m - 1))).map comb := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hk_pos : 0 < k := by omega
    have h_ins := h_sm1.ext (insert_law h_sm hm_pos (0 : Fin (k + 1 + 1)))
    rw [h_ins, Measure.map_map hpair_meas (insert_cont (0 : Fin (k + 1 + 1))).measurable]
    have hcomp : pairSum ∘ (fun p : ℝ × Vec (k + 1) => SimplexCone.insert (0 : Fin (k + 1 + 1)) p.1 p.2) =
        comb ∘ (Prod.map id (fun z : Vec (k + 1) => z (0 : Fin (k + 1)))) := by
      funext ⟨s, z⟩
      simp only [Function.comp_apply, pairSum, comb, Prod.map_apply, id_eq]
      have h0 : SimplexCone.insert (0 : Fin (k + 1 + 1)) s z 0 = s := insert_same 0 s z
      have h1 : SimplexCone.insert (0 : Fin (k + 1 + 1)) s z 1 = (1 - s) * z 0 := by
        have hsucc : (0 : Fin (k + 1 + 1)).succAbove (0 : Fin (k + 1)) = (1 : Fin (k + 1 + 1)) := by
          ext; simp [Fin.succAbove, Nat.mod_eq_of_lt (by omega : 1 < k + 1 + 1)]
        rw [← hsucc, insert_rest]
      rw [h0, h1]
    rw [hcomp, ← Measure.map_map hcomb_meas
      (measurable_id.prodMap (measurable_pi_apply (0 : Fin (k + 1))))]
    rw [← Measure.map_prod_map (beta (k + 1)) (simple (k + 1)) measurable_id
      (measurable_pi_apply (0 : Fin (k + 1))), Measure.map_id, Nat.add_sub_cancel,
      beta_projection hk_pos 0]
  rw [hstep1]
  have : IsProbabilityMeasure (((beta m).prod (beta (m - 1))).map comb) :=
    Measure.isProbabilityMeasure_map hcomb_meas.aemeasurable
  apply Measure.ext_of_Iic
  intro c
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (((beta m).prod (beta (m - 1))).map comb).real (Iic c) = (beta2 m).real (Iic c)
  have hcomb_ae : ∀ᵐ p ∂((beta m).prod (beta (m - 1))), comb p ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (beta_ae m),
      Measure.quasiMeasurePreserving_snd.ae (beta_ae (m - 1))] with p hp hq
    constructor
    · have : 0 < (1 - p.1) * p.2 := mul_pos (sub_pos.mpr hp.2) hq.1
      dsimp only [comb]; linarith [hp.1]
    · dsimp only [comb]
      have : (1 - p.1) * p.2 < (1 - p.1) * 1 := mul_lt_mul_of_pos_left hq.2 (sub_pos.mpr hp.2)
      linarith
  rcases le_or_gt c 0 with hc0 | hc0
  · have hL : (((beta m).prod (beta (m - 1))).map comb) (Iic c) = 0 := by
      rw [Measure.map_apply hcomb_meas measurableSet_Iic]
      have hn : ∀ᵐ p ∂((beta m).prod (beta (m - 1))), p ∉ comb ⁻¹' Iic c :=
        hcomb_ae.mono fun p hp hle => not_lt_of_ge (hle.trans hc0) hp.1
      exact measure_mono_null (fun p hp => not_not.mpr hp) (ae_iff.mp hn)
    have hR : (beta2 m) (Iic c) = 0 := by
      have hn : ∀ᵐ u ∂beta2 m, u ∉ Iic c :=
        (beta2_ae m).mono fun u hu hle => not_lt_of_ge (hle.trans hc0) hu.1
      exact measure_mono_null (fun u hu => not_not.mpr hu) (ae_iff.mp hn)
    simp [Measure.real, hL, hR]
  rcases le_or_gt 1 c with hc1 | hc1
  · have hL : (((beta m).prod (beta (m - 1))).map comb) (Iic c) = 1 := by
      rw [Measure.map_apply hcomb_meas measurableSet_Iic]
      have hm1 : ∀ᵐ p ∂((beta m).prod (beta (m - 1))), p ∈ comb ⁻¹' Iic c :=
        hcomb_ae.mono fun p hp => hp.2.le.trans hc1
      exact (prob_compl_eq_zero_iff (measurableSet_Iic.preimage hcomb_meas)).mp (ae_iff.mp hm1)
    have hR : (beta2 m) (Iic c) = 1 := by
      have : ∀ᵐ u ∂beta2 m, u ∈ Iic c := (beta2_ae m).mono fun u hu => hu.2.le.trans hc1
      exact (prob_compl_eq_zero_iff measurableSet_Iic).mp (ae_iff.mp this)
    simp [Measure.real, hL, hR]
  -- Core case: c ∈ (0, 1)
  have hc_mem : c ∈ Icc (0 : ℝ) 1 := ⟨hc0.le, hc1.le⟩
  rw [beta2_real_Iic hm hc_mem, map_real hcomb_meas measurableSet_Iic,
    prod_real (measurableSet_Iic.preimage hcomb_meas), beta_integral]
  -- Evaluate inner slice integral for each s ∈ (0, 1)
  have hinner : ∀ s ∈ Ioo (0 : ℝ) 1,
      dens m s * (beta (m - 1)).real (Prod.mk s ⁻¹' (comb ⁻¹' Iic c)) =
      (Ioc (0 : ℝ) c).indicator (fun s => dens m s - (m : ℝ) * (1 - c) ^ (m - 1)) s := by
    intro s hs
    have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
    by_cases hsc : s ≤ c
    · have hpre : Prod.mk s ⁻¹' (comb ⁻¹' Iic c) = Iic ((c - s) / (1 - s)) := by
        ext t
        simp only [mem_preimage, comb, mem_Iic, le_div_iff₀ hs1]
        constructor <;> intro h <;> linarith
      have harg : (c - s) / (1 - s) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hsc) hs1.le, (div_le_one hs1).mpr (by linarith [hc1])⟩
      rw [hpre, beta_real_Iic hm1_pos harg, indicator_of_mem (show s ∈ Ioc (0 : ℝ) c from ⟨hs.1, hsc⟩)]
      have hfrac : 1 - (c - s) / (1 - s) = (1 - c) / (1 - s) := by field_simp; ring
      rw [hfrac, div_pow, dens, mul_sub, mul_one, mul_assoc,
        mul_div_cancel₀ _ (pow_ne_zero _ hs1.ne')]
    · push Not at hsc
      have hpre_null : (beta (m - 1)) (Prod.mk s ⁻¹' (comb ⁻¹' Iic c)) = 0 := by
        have hn : ∀ᵐ t ∂beta (m - 1), t ∉ Prod.mk s ⁻¹' (comb ⁻¹' Iic c) := by
          filter_upwards [beta_ae (m - 1)] with t ht hmem
          change s + (1 - s) * t ≤ c at hmem
          have : 0 < (1 - s) * t := mul_pos hs1 ht.1
          linarith
        exact measure_mono_null (fun t ht => not_not.mpr ht) (ae_iff.mp hn)
      rw [Measure.real, hpre_null, ENNReal.toReal_zero, mul_zero,
        indicator_of_notMem (show s ∉ Ioc (0 : ℝ) c from fun h => not_le_of_gt hsc h.2)]
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rw [setIntegral_congr_fun measurableSet_Ioo hinner]
  have hinter : Ioo (0 : ℝ) 1 ∩ Ioc (0 : ℝ) c = Ioc (0 : ℝ) c :=
    inter_eq_right.mpr fun s hs => ⟨hs.1, hs.2.trans_lt hc1⟩
  rw [setIntegral_indicator measurableSet_Ioc, hinter, ← intervalIntegral.integral_of_le hc0.le]
  rw [intervalIntegral.integral_sub ((dens_cont m).intervalIntegrable 0 c)
    (intervalIntegrable_const)]
  have hdens_int : (∫ s in (0 : ℝ)..c, dens m s) = 1 - (1 - c) ^ m := by
    have hfull := tail_power hm_pos 1 0
    have htail := tail_power hm_pos 1 c
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      ((dens_cont m).intervalIntegrable 0 c (μ := volume))
      ((dens_cont m).intervalIntegrable c 1 (μ := volume))
    simp only [dens, sub_zero, one_pow] at hfull htail hadd ⊢
    linarith
  rw [hdens_int, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

/-- **Weighted coupling for `β₂(m)`**: for every `m ≥ 2`, `beta2 m` is `Weighted` at
threshold `m + 1` with mean `2 / (m + 1)`. -/
theorem beta2_weighted {m : ℕ} (hm : 2 ≤ m) :
    Weighted (beta2 m) (m + 1) (2 / ((m + 1 : ℕ) : ℝ)) := by
  intro n w T hT hw hsum
  rw [← beta2_eq_pairSum hm]
  have hm1 : 2 ≤ m + 1 := by omega
  have hj := frame_joint hm1 w hT hw hsum
  apply hj.push (fun _ z => z 0 + z 1)
    (fun _ => (measurable_pi_apply (0 : Fin (m + 1))).add (measurable_pi_apply (1 : Fin (m + 1))))
    (level_closed _ _).measurableSet
  intro x hx
  have he (j : Fin (m + 1)) : ∑ i, w i * x i j = T := by
    have hj' := congrFun (show ∑ i, w i • x i = fun _ : Fin (m + 1) => T from hx) j
    rwa [Finset.sum_apply] at hj'
  change ∑ i, w i * (x i 0 + x i 1) = (∑ i, w i) * (2 / ((m + 1 : ℕ) : ℝ))
  simp only [mul_add, Finset.sum_add_distrib, he 0, he 1, hsum]
  have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp; ring

/-! ## Section 3: Exact Layer-Cake Triangle Law `ηUT` and Second Marginal -/

/-- The layer-cake triangle `{(u, t) : u ∈ [0, 1], -a u ≤ t ≤ b u}`. -/
def layerTri (a b : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (-a * p.1) (b * p.1)}

lemma layerTri_compact (a b : ℝ) : IsCompact (layerTri a b) := by
  have hc1 : IsClosed {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1} :=
    isClosed_Icc.preimage continuous_fst
  have hc2 : IsClosed {p : ℝ × ℝ | -a * p.1 ≤ p.2} :=
    isClosed_le (continuous_const.mul continuous_fst) continuous_snd
  have hc3 : IsClosed {p : ℝ × ℝ | p.2 ≤ b * p.1} :=
    isClosed_le continuous_snd (continuous_const.mul continuous_fst)
  have hcl : IsClosed (layerTri a b) := by
    have heq : layerTri a b = ({p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1} ∩ {p : ℝ × ℝ | -a * p.1 ≤ p.2}) ∩
        {p : ℝ × ℝ | p.2 ≤ b * p.1} := by
      ext ⟨u, t⟩; simp [layerTri, mem_Icc, and_assoc]
    rw [heq]
    exact (hc1.inter hc2).inter hc3
  have hsub : layerTri a b ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-max |a| |b|) (max |a| |b|) := by
    rintro ⟨u, t⟩ ⟨hu, ht⟩
    refine ⟨hu, ?_, ?_⟩
    · have : -max |a| |b| ≤ -a * u := by
        have h1 : |a| ≤ max |a| |b| := le_max_left _ _
        have h2 : a ≤ |a| := le_abs_self a
        have h3 : -|a| ≤ a := neg_abs_le a
        nlinarith [hu.1, hu.2, abs_nonneg a]
      linarith [ht.1]
    · have : b * u ≤ max |a| |b| := by
        have h1 : |b| ≤ max |a| |b| := le_max_right _ _
        have h2 : b ≤ |b| := le_abs_self b
        have h3 : -|b| ≤ b := neg_abs_le b
        nlinarith [hu.1, hu.2, abs_nonneg b]
      linarith [ht.2]
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hcl hsub

/-- Linear shear `(u, v) ↦ (u, ((b - a) / 2) * u + ((a + b) / 2) * v)` mapping
`{(u, v) : |v| ≤ u}` onto `layerTri a b`. -/
def shearMap (a b : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
    (((b - a) / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      ((a + b) / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The layer-cake joint measure of `(U, T)` on `layerTri a b`. -/
def etaUT (m : ℕ) (a b : ℝ) : Measure (ℝ × ℝ) :=
  (((beta2 m).prod segmentLaw).map (stretch id (fun _ => (0 : ℝ)))).map (shearMap a b)

lemma etaUT_prob {m : ℕ} (hm : 2 ≤ m) (a b : ℝ) :
    IsProbabilityMeasure (etaUT m a b) := by
  have := beta2_prob hm
  have := segment_body.prob volume
  have h1 : IsProbabilityMeasure (((beta2 m).prod segmentLaw).map (stretch id (fun _ => (0 : ℝ)))) :=
    Measure.isProbabilityMeasure_map (stretch_cont continuous_id continuous_const).measurable.aemeasurable
  exact Measure.isProbabilityMeasure_map (shearMap a b).continuous.measurable.aemeasurable

lemma etaUT_ae {m : ℕ} (hm : 2 ≤ m) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᵐ p ∂etaUT m a b, p ∈ layerTri a b := by
  have := beta2_prob hm
  have := segment_body.prob volume
  have hf : Continuous (fun q : ℝ × ℝ => shearMap a b (stretch id (fun _ => (0 : ℝ)) q)) :=
    (shearMap a b).continuous.comp (stretch_cont continuous_id continuous_const)
  rw [etaUT, Measure.map_map (shearMap a b).continuous.measurable
    (stretch_cont continuous_id continuous_const).measurable]
  apply (ae_map_iff hf.measurable.aemeasurable (layerTri_compact a b).measurableSet).mpr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (beta2_ae m),
    Measure.quasiMeasurePreserving_snd.ae (segment_body.support volume)] with ⟨u, w⟩ hu hw
  have hval : shearMap a b (stretch id (fun _ => (0 : ℝ)) (u, w)) =
      (u, ((b - a) / 2) * u + ((a + b) / 2) * (u * w)) := by
    ext <;> simp [shearMap, stretch]
  rw [hval]
  have hw1 : 0 ≤ w + 1 := by linarith [hw.1]
  have hw2 : 0 ≤ 1 - w := by linarith [hw.2]
  have hu0 : 0 ≤ u := hu.1.le
  have hab : 0 < a + b := add_pos ha hb
  refine ⟨Ioo_subset_Icc_self hu, ?_, ?_⟩
  · have hpos : 0 ≤ (a + b) * u * (w + 1) := by positivity
    linarith
  · have hpos : 0 ≤ (a + b) * u * (1 - w) := by positivity
    linarith

lemma etaUT_weighted {m : ℕ} (hm : 2 ≤ m) (a b : ℝ) :
    Weighted (etaUT m a b) (m + 1) (2 / ((m + 1 : ℕ) : ℝ), (b - a) / ((m + 1 : ℕ) : ℝ)) := by
  have := beta2_prob hm
  have := segment_body.prob volume
  have h1 : Weighted (((beta2 m).prod segmentLaw).map (stretch id (fun _ => (0 : ℝ))))
      (m + 1) (2 / ((m + 1 : ℕ) : ℝ), 0) := by
    apply Weighted.extend (beta2_weighted hm) segment_weighted (by decide)
      isCompact_Icc isCompact_Icc
      ((beta2_ae m).mono fun _ hu => Ioo_subset_Icc_self hu)
      (segment_body.support volume)
      continuous_id (fun _ hu => hu) LinearMap.id 0 (fun _ _ => by simp)
    have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [LinearMap.id_coe, id_eq, zero_add]
    rw [mul_div_cancel₀ _ hne]; norm_num
  have h2 : Weighted (etaUT m a b) (m + 1) (shearMap a b (2 / ((m + 1 : ℕ) : ℝ), 0)) :=
    Weighted.linear h1 (shearMap a b)
  have hpt : shearMap a b (2 / ((m + 1 : ℕ) : ℝ), 0) =
      (2 / ((m + 1 : ℕ) : ℝ), (b - a) / ((m + 1 : ℕ) : ℝ)) := by
    ext <;> (simp [shearMap]; try ring)
  rwa [hpt] at h2

private lemma segmentLaw_real_Iic (x : ℝ) :
    segmentLaw.real (Iic x) = max 0 (min 1 ((x + 1) / 2)) := by
  have hvol : (volume : Measure ℝ) unitSegment = ENNReal.ofReal 2 := by
    change (volume : Measure ℝ) (Icc (-1 : ℝ) 1) = ENNReal.ofReal 2
    rw [Real.volume_Icc]; norm_num
  have hmeas : segmentLaw (Iic x) = ENNReal.ofReal (max 0 (min 1 ((x + 1) / 2))) := by
    rw [segmentLaw, uniform, hvol, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply' isClosed_Icc.measurableSet]
    have hinter : Iic x ∩ Icc (-1 : ℝ) 1 = Icc (-1) (min x 1) := by
      ext y; simp [mem_Iic, mem_Icc]; tauto
    rw [hinter, Real.volume_Icc, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    rcases le_total x (-1) with h1 | h1
    · rw [min_eq_left (by linarith : x ≤ 1),
        min_eq_right (by linarith : (x + 1) / 2 ≤ 1),
        max_eq_left (by linarith : (x + 1) / 2 ≤ 0),
        ENNReal.ofReal_of_nonpos (by linarith : (2 : ℝ)⁻¹ * (x - -1) ≤ 0),
        ENNReal.ofReal_zero]
    · rcases le_total x 1 with h2 | h2
      · rw [min_eq_left h2, min_eq_right (by linarith : (x + 1) / 2 ≤ 1),
          max_eq_right (by linarith : (0 : ℝ) ≤ (x + 1) / 2)]
        congr 1; ring
      · rw [min_eq_right h2, min_eq_left (by linarith : (1 : ℝ) ≤ (x + 1) / 2),
          max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
        congr 1; norm_num
  rw [Measure.real, hmeas, ENNReal.toReal_ofReal (le_max_left _ _)]

private lemma linear_pow_antideriv {m : ℕ} (hm : 2 ≤ m) (k : ℝ) (u : ℝ) :
    HasDerivAt (fun x : ℝ =>
        -(x - k) * (1 - x) ^ (m - 1) / ((m : ℝ) - 1) -
          (1 - x) ^ m / ((m : ℝ) * ((m : ℝ) - 1)))
      ((u - k) * (1 - u) ^ (m - 2)) u := by
  have hm1 : 1 ≤ m := by omega
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm1]; simp
  have hsub : m - 1 - 1 = m - 2 := by omega
  have h0 : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
  have hA : HasDerivAt (fun x : ℝ => -(x - k)) (-1) u := by
    have h : HasDerivAt (fun x : ℝ => k - x) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub k
    have heq : (fun x : ℝ => -(x - k)) = (fun x : ℝ => k - x) := by funext x; ring
    rwa [heq]
  have hB : HasDerivAt (fun x : ℝ => (1 - x) ^ (m - 1))
      (((m - 1 : ℕ) : ℝ) * (1 - u) ^ (m - 1 - 1) * (-1)) u :=
    h0.pow (m - 1)
  have hC : HasDerivAt (fun x : ℝ => (1 - x) ^ m)
      ((m : ℝ) * (1 - u) ^ (m - 1) * (-1)) u :=
    h0.pow m
  have h1 := (hA.mul hB).div_const ((m : ℝ) - 1)
  have h2 := hC.div_const ((m : ℝ) * ((m : ℝ) - 1))
  refine (h1.sub h2).congr_deriv ?_
  rw [hcast, hsub]
  field_simp
  ring

private lemma integral_linear_pow {m : ℕ} (hm : 2 ≤ m) (k : ℝ) :
    (∫ u in k..(1 : ℝ), (u - k) * (1 - u) ^ (m - 2)) =
      (1 - k) ^ m / ((m : ℝ) * ((m : ℝ) - 1)) := by
  have hm0 : m ≠ 0 := by omega
  have hm1 : m - 1 ≠ 0 := by omega
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => linear_pow_antideriv hm k u)
    ((by fun_prop : Continuous fun u : ℝ => (u - k) * (1 - u) ^ (m - 2)).intervalIntegrable k 1)
  rw [h]
  simp [zero_pow hm0, zero_pow hm1]

private lemma bicone_pow_integral_left {m : ℕ} (hm : 2 ≤ m) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : c ∈ Icc (-a) 0) :
    (∫ t in (-a)..c, (m : ℝ) / (a + b) * (biconeProfile a b t) ^ (m - 1)) =
      a / (a + b) * (1 + c / a) ^ m := by
  have hm1 : 1 ≤ m := by omega
  have hEq : Set.EqOn (fun t => (m : ℝ) / (a + b) * (biconeProfile a b t) ^ (m - 1))
      (fun t => (m : ℝ) / (a + b) * (1 + t / a) ^ (m - 1)) (uIcc (-a) c) := by
    intro t ht
    rw [uIcc_of_le hc.1] at ht
    dsimp only
    rw [biconeProfile_eq_left ha hb (ht.2.trans hc.2)]
  rw [intervalIntegral.integral_congr hEq]
  have hderiv : ∀ t ∈ uIcc (-a) c,
      HasDerivAt (fun x : ℝ => a / (a + b) * (1 + x / a) ^ m)
        ((m : ℝ) / (a + b) * (1 + t / a) ^ (m - 1)) t := by
    intro t _
    have h0 : HasDerivAt (fun x : ℝ => 1 + x / a) (1 / a) t := by
      simpa using ((hasDerivAt_id t).div_const a).const_add (1 : ℝ)
    have h1 := (h0.pow m).const_mul (a / (a + b))
    refine h1.congr_deriv ?_
    have ha_ne : a ≠ 0 := ha.ne'
    have hab_ne : a + b ≠ 0 := (add_pos ha hb).ne'
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun t : ℝ => (m : ℝ) / (a + b) * (1 + t / a) ^ (m - 1)).intervalIntegrable _ _)]
  have hm0 : m ≠ 0 := by omega
  have hneg : 1 + (-a) / a = 0 := by field_simp [ha.ne']; ring
  rw [hneg, zero_pow hm0, mul_zero, sub_zero]

private lemma bicone_pow_integral_right {m : ℕ} (hm : 2 ≤ m) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : c ∈ Icc (0 : ℝ) b) :
    (∫ t in (0 : ℝ)..c, (m : ℝ) / (a + b) * (biconeProfile a b t) ^ (m - 1)) =
      b / (a + b) * (1 - (1 - c / b) ^ m) := by
  have hEq : Set.EqOn (fun t => (m : ℝ) / (a + b) * (biconeProfile a b t) ^ (m - 1))
      (fun t => (m : ℝ) / (a + b) * (1 - t / b) ^ (m - 1)) (uIcc 0 c) := by
    intro t ht
    rw [uIcc_of_le hc.1] at ht
    dsimp only
    rw [biconeProfile_eq_right ha hb ht.1]
  rw [intervalIntegral.integral_congr hEq]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) c,
      HasDerivAt (fun x : ℝ => -(b / (a + b)) * (1 - x / b) ^ m)
        ((m : ℝ) / (a + b) * (1 - t / b) ^ (m - 1)) t := by
    intro t _
    have h0 : HasDerivAt (fun x : ℝ => 1 - x / b) (-(1 / b)) t := by
      simpa using ((hasDerivAt_id t).div_const b).const_sub (1 : ℝ)
    have h1 := (h0.pow m).const_mul (-(b / (a + b)))
    refine h1.congr_deriv ?_
    have hb_ne : b ≠ 0 := hb.ne'
    have hab_ne : a + b ≠ 0 := (add_pos ha hb).ne'
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun t : ℝ => (m : ℝ) / (a + b) * (1 - t / b) ^ (m - 1)).intervalIntegrable _ _)]
  simp; ring

/-- Exact second marginal of `etaUT m a b`: density `(m / (a + b)) * (biconeProfile a b t)^(m - 1)`
on `[-a, b]`. -/
theorem etaUT_snd {m : ℕ} (hm : 2 ≤ m) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (etaUT m a b).map Prod.snd =
      (volume.restrict (Icc (-a) b)).withDensity
        (fun t => ENNReal.ofReal ((m : ℝ) / (a + b) * (biconeProfile a b t) ^ (m - 1))) := by
  have := beta2_prob hm
  have := segment_body.prob volume
  have := etaUT_prob hm a b
  let densT : ℝ → ℝ := fun t => (m : ℝ) / (a + b) * (biconeProfile a b t) ^ (m - 1)
  let ν : Measure ℝ := (volume.restrict (Icc (-a) b)).withDensity (fun t => ENNReal.ofReal (densT t))
  have hdensT_cont : Continuous densT := by
    unfold densT; exact continuous_const.mul ((biconeProfile_cont a b).pow _)
  have hdensT_nn : ∀ t ∈ Icc (-a) b, 0 ≤ densT t := fun t ht =>
    mul_nonneg (div_nonneg (Nat.cast_nonneg m) (add_pos ha hb).le)
      (pow_nonneg (biconeProfile_mem_Icc ha hb ht).1 _)
  have hν_prob : IsProbabilityMeasure ν := by
    have hi : IntegrableOn densT (Icc (-a) b) :=
      hdensT_cont.continuousOn.integrableOn_compact isCompact_Icc
    have hn : 0 ≤ᵐ[volume.restrict (Icc (-a) b)] densT :=
      (ae_restrict_mem isClosed_Icc.measurableSet).mono hdensT_nn
    constructor
    dsimp only [ν]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi hn, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -a ≤ b)]
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hdensT_cont.intervalIntegrable (-a) 0 (μ := volume))
      (hdensT_cont.intervalIntegrable 0 b (μ := volume))).symm
    rw [hsplit, bicone_pow_integral_left hm ha hb (c := 0) ⟨by linarith, le_rfl⟩,
      bicone_pow_integral_right hm ha hb (c := b) ⟨hb.le, le_rfl⟩]
    have hm0 : m ≠ 0 := by omega
    have h1 : 1 - b / b = 0 := by rw [div_self hb.ne', sub_self]
    have hsum : a / (a + b) * (1 + 0 / a) ^ m + b / (a + b) * (1 - (1 - b / b) ^ m) = 1 := by
      rw [h1, zero_pow hm0, zero_div, add_zero, one_pow, sub_zero, mul_one, mul_one,
        ← add_div, div_self (add_pos ha hb).ne']
    rw [hsum, ENNReal.ofReal_one]
  -- Represent (etaUT m a b).map Prod.snd as map of (beta2 m).prod segmentLaw
  let φ : ℝ × ℝ → ℝ := fun p => ((b - a) / 2) * p.1 + ((a + b) / 2) * (p.1 * p.2)
  have hφ_cont : Continuous φ := by unfold φ; fun_prop
  have hmap_eq : (etaUT m a b).map Prod.snd = ((beta2 m).prod segmentLaw).map φ := by
    rw [etaUT, Measure.map_map measurable_snd (shearMap a b).continuous.measurable,
      Measure.map_map (measurable_snd.comp (shearMap a b).continuous.measurable)
        (stretch_cont continuous_id continuous_const).measurable]
    congr 1; funext ⟨u, w⟩; simp [φ, shearMap, stretch]
  rw [hmap_eq]
  have : IsProbabilityMeasure (((beta2 m).prod segmentLaw).map φ) :=
    Measure.isProbabilityMeasure_map hφ_cont.measurable.aemeasurable
  apply Measure.ext_of_Iic
  intro c
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (((beta2 m).prod segmentLaw).map φ).real (Iic c) = ν.real (Iic c)
  have hφ_ae : ∀ᵐ p ∂((beta2 m).prod segmentLaw), φ p ∈ Icc (-a) b := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (beta2_ae m),
      Measure.quasiMeasurePreserving_snd.ae (segment_body.support volume)] with ⟨u, w⟩ hu hw
    change ((b - a) / 2) * u + ((a + b) / 2) * (u * w) ∈ Icc (-a) b
    have hw1 : 0 ≤ w + 1 := by linarith [hw.1]
    have hw2 : 0 ≤ 1 - w := by linarith [hw.2]
    have hu0 : 0 ≤ u := hu.1.le
    have hu1 : u < 1 := hu.2
    have hab : 0 < a + b := add_pos ha hb
    have hlo : -a * u ≤ ((b - a) / 2) * u + ((a + b) / 2) * (u * w) := by
      have : 0 ≤ (a + b) * u * (w + 1) := by positivity
      linarith
    have hhi : ((b - a) / 2) * u + ((a + b) / 2) * (u * w) ≤ b * u := by
      have : 0 ≤ (a + b) * u * (1 - w) := by positivity
      linarith
    exact ⟨by nlinarith [ha, hu1], by nlinarith [hb, hu1]⟩
  have hν_ae : ∀ᵐ t ∂ν, t ∈ Icc (-a) b :=
    (ae_restrict_mem isClosed_Icc.measurableSet).filter_mono
      (withDensity_absolutelyContinuous (volume.restrict (Icc (-a) b)) _).ae_le
  -- Boundary cases c ≤ -a and b ≤ c
  rcases le_or_gt c (-a) with hca | hca
  · have hL : (((beta2 m).prod segmentLaw).map φ) (Iic c) = 0 := by
      rw [Measure.map_apply hφ_cont.measurable measurableSet_Iic]
      have hn : ∀ᵐ p ∂((beta2 m).prod segmentLaw), p ∉ φ ⁻¹' Iic c := by
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (beta2_ae m),
          Measure.quasiMeasurePreserving_snd.ae (segment_body.support volume)] with ⟨u, w⟩ hu hw hle
        change ((b - a) / 2) * u + ((a + b) / 2) * (u * w) ≤ c at hle
        have hw1 : 0 ≤ w + 1 := by linarith [hw.1]
        have hu0 : 0 ≤ u := hu.1.le
        have hu1 : u < 1 := hu.2
        have hab : 0 < a + b := add_pos ha hb
        have hlo : -a * u ≤ ((b - a) / 2) * u + ((a + b) / 2) * (u * w) := by
          have : 0 ≤ (a + b) * u * (w + 1) := by positivity
          linarith
        nlinarith [ha, hu1, hca]
      exact measure_mono_null (fun p hp => not_not.mpr hp) (ae_iff.mp hn)
    have hR : ν (Iic c) = 0 := by
      dsimp only [ν]
      rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
      have hsub : Iic c ∩ Icc (-a) b ⊆ {(-a)} := by
        intro t ⟨ht1, ht2⟩; exact mem_singleton_iff.mpr (le_antisymm (ht1.trans hca) ht2.1)
      have hzero : volume (Iic c ∩ Icc (-a) b) = 0 :=
        measure_mono_null hsub (measure_singleton _)
      rw [Measure.restrict_eq_zero.mpr hzero, lintegral_zero_measure]
    simp [Measure.real, hL, hR]
  rcases le_or_gt b c with hbc | hbc
  · have hL : (((beta2 m).prod segmentLaw).map φ) (Iic c) = 1 := by
      have : ∀ᵐ p ∂((beta2 m).prod segmentLaw), φ p ∈ Iic c :=
        hφ_ae.mono fun p hp => hp.2.trans hbc
      rw [Measure.map_apply hφ_cont.measurable measurableSet_Iic]
      exact (prob_compl_eq_zero_iff (measurableSet_Iic.preimage hφ_cont.measurable)).mp (ae_iff.mp this)
    have hR : ν (Iic c) = 1 := by
      have : ∀ᵐ t ∂ν, t ∈ Iic c := hν_ae.mono fun t ht => ht.2.trans hbc
      exact (prob_compl_eq_zero_iff measurableSet_Iic).mp (ae_iff.mp this)
    simp [Measure.real, hL, hR]
  -- Interior case: c ∈ (-a, b)
  have hν_val : ν.real (Iic c) = ∫ t in (-a)..c, densT t := by
    have h1 : ν (Iic c) = ENNReal.ofReal (∫ t in (-a)..c, densT t) := by
      dsimp only [ν]
      rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
      have hinter : Iic c ∩ Icc (-a) b = Icc (-a) c := by
        ext t; simp only [mem_inter_iff, mem_Iic, mem_Icc]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans hbc.le⟩⟩
      rw [hinter]
      have hi : IntegrableOn densT (Icc (-a) c) :=
        hdensT_cont.continuousOn.integrableOn_compact isCompact_Icc
      have hn : 0 ≤ᵐ[volume.restrict (Icc (-a) c)] densT :=
        (ae_restrict_mem isClosed_Icc.measurableSet).mono fun t ht =>
          hdensT_nn t ⟨ht.1, ht.2.trans hbc.le⟩
      rw [← ofReal_integral_eq_lintegral_ofReal hi hn, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hca.le]
    rw [Measure.real, h1, ENNReal.toReal_ofReal]
    exact intervalIntegral.integral_nonneg hca.le fun t ht =>
      hdensT_nn t ⟨ht.1, ht.2.trans hbc.le⟩
  rw [hν_val, map_real hφ_cont.measurable measurableSet_Iic,
    prod_real (measurableSet_Iic.preimage hφ_cont.measurable), beta2_integral]
  -- For u ∈ (0, 1), slice measure of {w | φ (u, w) ≤ c} under segmentLaw
  have hslice : ∀ u ∈ Ioo (0 : ℝ) 1,
      segmentLaw.real (Prod.mk u ⁻¹' (φ ⁻¹' Iic c)) =
        max 0 (min 1 ((c + a * u) / ((a + b) * u))) := by
    intro u hu
    have hu_pos : 0 < u := hu.1
    have hpos : 0 < ((a + b) / 2) * u := by positivity
    have hpre : Prod.mk u ⁻¹' (φ ⁻¹' Iic c) =
        Iic ((c - ((b - a) / 2) * u) / (((a + b) / 2) * u)) := by
      ext w
      simp only [mem_preimage, φ, mem_Iic, le_div_iff₀ hpos]
      constructor <;> intro h <;> linarith
    rw [hpre, segmentLaw_real_Iic]
    congr 2
    have hu_ne : u ≠ 0 := hu.1.ne'
    have hab_ne : a + b ≠ 0 := (add_pos ha hb).ne'
    field_simp; ring
  have hab_ne : a + b ≠ 0 := (add_pos ha hb).ne'
  rcases le_or_gt c 0 with hc0 | hc0
  · -- Subcase -a < c ≤ 0
    have hR := bicone_pow_integral_left hm ha hb ⟨hca.le, hc0⟩
    rw [show (∫ t in (-a)..c, densT t) = a / (a + b) * (1 + c / a) ^ m from hR]
    let k := -c / a
    have hk_mem : k ∈ Ico (0 : ℝ) 1 :=
      ⟨div_nonneg (neg_nonneg.mpr hc0) ha.le, (div_lt_one ha).mpr (by linarith)⟩
    have hcongr : ∀ u ∈ Ioo (0 : ℝ) 1,
        beta2Dens m u * segmentLaw.real (Prod.mk u ⁻¹' (φ ⁻¹' Iic c)) =
        (Ioc k 1).indicator
          (fun u => (m : ℝ) * ((m : ℝ) - 1) * (a / (a + b)) * ((u - k) * (1 - u) ^ (m - 2))) u := by
      intro u hu
      rw [hslice u hu]
      by_cases hku : k < u
      · have harg_nn : 0 ≤ (c + a * u) / ((a + b) * u) := by
          apply div_nonneg _ (mul_pos (add_pos ha hb) hu.1).le
          have : -c < a * u := (div_lt_iff₀ ha).mp hku |> fun h => by linarith
          linarith
        have harg_le : (c + a * u) / ((a + b) * u) ≤ 1 := by
          rw [div_le_one (mul_pos (add_pos ha hb) hu.1)]
          nlinarith [hu.1, hb, hc0]
        rw [min_eq_right harg_le, max_eq_right harg_nn,
          indicator_of_mem (show u ∈ Ioc k 1 from ⟨hku, hu.2.le⟩)]
        unfold beta2Dens k
        have ha_ne : a ≠ 0 := ha.ne'
        have hu_ne : u ≠ 0 := hu.1.ne'
        field_simp; ring
      · push Not at hku
        have harg_np : (c + a * u) / ((a + b) * u) ≤ 0 := by
          apply div_nonpos_of_nonpos_of_nonneg _ (mul_pos (add_pos ha hb) hu.1).le
          have : a * u ≤ -c := (le_div_iff₀ ha).mp hku |> fun h => by linarith
          linarith
        rw [min_eq_right (harg_np.trans zero_le_one), max_eq_left harg_np, mul_zero,
          indicator_of_notMem (show u ∉ Ioc k 1 from fun h => not_lt_of_ge hku h.1)]
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo hcongr,
      setIntegral_indicator measurableSet_Ioc,
      show Ioo (0 : ℝ) 1 ∩ Ioc k 1 = Ioo k 1 by
        ext u; simp only [mem_inter_iff, mem_Ioo, mem_Ioc]
        exact ⟨fun ⟨⟨_, h2⟩, h3, _⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨hk_mem.1.trans_lt h1, h2⟩, h1, h2.le⟩⟩,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hk_mem.2.le,
      intervalIntegral.integral_const_mul, integral_linear_pow hm k]
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have h1k : 1 - k = 1 + c / a := by dsimp only [k]; ring
    rw [h1k]; field_simp
  · -- Subcase 0 < c < b
    have hR : (∫ t in (-a)..c, densT t) = 1 - b / (a + b) * (1 - c / b) ^ m := by
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        (hdensT_cont.intervalIntegrable (-a) 0 (μ := volume))
        (hdensT_cont.intervalIntegrable 0 c (μ := volume))).symm
      rw [hsplit, bicone_pow_integral_left hm ha hb (c := 0) ⟨by linarith, le_rfl⟩,
        bicone_pow_integral_right hm ha hb (c := c) ⟨hc0.le, hbc.le⟩]
      simp only [zero_div, add_zero, one_pow, mul_one]
      rw [mul_sub, mul_one, ← add_sub_assoc, ← add_div, div_self hab_ne]
    rw [hR]
    let k := c / b
    have hk_mem : k ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos hc0 hb, (div_lt_one hb).mpr hbc⟩
    have hcongr : ∀ u ∈ Ioo (0 : ℝ) 1,
        beta2Dens m u * segmentLaw.real (Prod.mk u ⁻¹' (φ ⁻¹' Iic c)) =
        beta2Dens m u - (Ioc k 1).indicator
          (fun u => (m : ℝ) * ((m : ℝ) - 1) * (b / (a + b)) * ((u - k) * (1 - u) ^ (m - 2))) u := by
      intro u hu
      rw [hslice u hu]
      by_cases hku : k < u
      · have hu_pos : 0 < u := hu.1
        have harg_nn : 0 ≤ (c + a * u) / ((a + b) * u) := by positivity
        have harg_le : (c + a * u) / ((a + b) * u) ≤ 1 := by
          rw [div_le_one (mul_pos (add_pos ha hb) hu.1)]
          have : c < b * u := (div_lt_iff₀ hb).mp hku |> fun h => by linarith
          linarith
        rw [min_eq_right harg_le, max_eq_right harg_nn,
          indicator_of_mem (show u ∈ Ioc k 1 from ⟨hku, hu.2.le⟩)]
        unfold beta2Dens k
        have hb_ne : b ≠ 0 := hb.ne'
        have hu_ne : u ≠ 0 := hu.1.ne'
        field_simp; ring
      · push Not at hku
        have harg_ge : 1 ≤ (c + a * u) / ((a + b) * u) := by
          rw [one_le_div (mul_pos (add_pos ha hb) hu.1)]
          have : b * u ≤ c := (le_div_iff₀ hb).mp hku |> fun h => by linarith
          linarith
        rw [min_eq_left harg_ge, max_eq_right zero_le_one, mul_one,
          indicator_of_notMem (show u ∉ Ioc k 1 from fun h => not_lt_of_ge hku h.1), sub_zero]
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo hcongr]
    have hi1 : IntegrableOn (beta2Dens m) (Ioo 0 1) :=
      ((beta2Dens_cont m).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hi2 : IntegrableOn
        ((Ioc k 1).indicator
          (fun u => (m : ℝ) * ((m : ℝ) - 1) * (b / (a + b)) * ((u - k) * (1 - u) ^ (m - 2))))
        (Ioo 0 1) := by
      refine IntegrableOn.indicator ?_ measurableSet_Ioc
      exact ((by fun_prop : Continuous fun u : ℝ =>
        (m : ℝ) * ((m : ℝ) - 1) * (b / (a + b)) * ((u - k) * (1 - u) ^ (m - 2))).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    rw [integral_sub hi1 hi2]
    have hfull1 : (∫ u in Ioo (0 : ℝ) 1, beta2Dens m u) = 1 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        beta2_integral_Icc hm 1]
      have hm0 : m ≠ 0 := by omega
      have hm1 : m - 1 ≠ 0 := by omega
      simp [zero_pow hm0, zero_pow hm1]
    rw [hfull1, setIntegral_indicator measurableSet_Ioc,
      show Ioo (0 : ℝ) 1 ∩ Ioc k 1 = Ioo k 1 by
        ext u; simp only [mem_inter_iff, mem_Ioo, mem_Ioc]
        exact ⟨fun ⟨⟨_, h2⟩, h3, _⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨hk_mem.1.trans h1, h2⟩, h1, h2.le⟩⟩,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hk_mem.2.le,
      intervalIntegral.integral_const_mul, integral_linear_pow hm k]
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    dsimp only [k]; field_simp

end AsymmetricBicone
end Wang

