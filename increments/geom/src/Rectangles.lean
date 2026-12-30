import Profiles

noncomputable section
open MeasureTheory Set Filter SimplexCone
open scoped ENNReal
namespace Wang

abbrev unitSegment := Icc (-1:ℝ) 1
abbrev heights := Icc (0:ℝ) 1
abbrev segmentLaw := uniform volume unitSegment

lemma segment_body : Body unitSegment := by
  refine ⟨isCompact_Icc,convex_Icc _ _,?_⟩
  rw [unitSegment,interior_Icc]
  exact nonempty_Ioo.mpr (by norm_num)

theorem segment_weighted : Weighted segmentLaw 2 0 := by
  let f := fun t : ℝ => -1 + (2:ℝ) • t
  have hf : Measurable f := by unfold f; fun_prop
  have hi : f '' heights = unitSegment := by
    ext y
    constructor
    · rintro ⟨t,⟨ht,ht'⟩,rfl⟩
      dsimp [unitSegment,mem_Icc,f,smul_eq_mul] at *
      constructor <;> linarith
    · rintro ⟨hl,hu⟩
      refine ⟨(y+1)/2,⟨by linarith,by linarith⟩,?_⟩
      simp only [f,smul_eq_mul]; ring
  have he : beta 1 = volume.restrict heights := by
    rw [beta,Measure.restrict_congr_set Ioo_ae_eq_Icc]
    simp [dens,show (fun _ : ℝ => (1:ℝ≥0∞)) = 1 from rfl,withDensity_one,heights]
  have hprob := beta_prob (d := 1) (by decide)
  have hm : (beta 1).map f = segmentLaw := by
    have hp : IsProbabilityMeasure ((beta 1).map f) :=
      Measure.isProbabilityMeasure_map hf.aemeasurable
    have hprop : (2:ℝ≥0∞) • (beta 1).map f = volume.restrict unitSegment := by
      ext S hS
      unfold heights unitSegment at hi
      rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply hf hS,he,
        Measure.restrict_apply' isClosed_Icc.measurableSet,inter_comm,
        Measure.restrict_apply' isClosed_Icc.measurableSet,inter_comm S,← hi,
        ← image_inter_preimage]
      unfold f
      rw [slice_volume volume _ _ (by norm_num : (0:ℝ) ≤ 2)]
      simp [Module.finrank_self]
    apply uniform_unique (a := (2:ℝ≥0∞)⁻¹)
    rw [← hprop,smul_smul,ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_smul]
  intro n w T ht hw hs
  rw [← hm]
  have hs' : ∑ i, w i = ((1+1:ℕ):ℝ)*T := hs
  apply (height_joint (d := 1) (by decide) w ht hw hs').push
    (fun _ => f) (fun _ => hf) (level_closed _ _).measurableSet
  intro z hz
  change ∑ i, w i * z i = T at hz
  change (∑ i, w i * (-1 + 2 * z i)) = (∑ i, w i) * 0
  simp only [mul_add,mul_neg,mul_one,Finset.sum_add_distrib,Finset.sum_neg_distrib,
    show ∀ i, w i * (2*z i) = 2*(w i*z i) from fun i => by ring, ← Finset.mul_sum,hz,hs]
  norm_num

lemma beta_two_profile : Profile volume heights (fun t => 1-t) (beta 2) := by
  refine ⟨2,?_⟩
  rw [beta,Measure.restrict_congr_set Ioo_ae_eq_Icc,← withDensity_smul 2
    (f := fun t : ℝ => ENNReal.ofReal (1-t)) (by fun_prop)]
  apply withDensity_congr_ae
  apply Eventually.of_forall
  intro t
  simp [dens,ENNReal.ofReal_mul,smul_eq_mul]

abbrev RectSpace := (ℝ × ℝ) × ℝ
abbrev rectVolume := ((volume : Measure ℝ).prod (volume : Measure ℝ)).prod (volume : Measure ℝ)
def strip (r : ℝ → ℝ) := band heights unitSegment r (fun _ => 0)
def rectangles (r s : ℝ → ℝ) : Set RectSpace :=
  band (strip r) unitSegment (fun p => s p.1) (fun _ => 0)

lemma strip_mem {r : ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ strip r) : p.1 ∈ heights := by
  obtain ⟨z,hz,rfl⟩ := hp
  exact hz.1

/-- Rectangles can change aspect ratio with height. Each radius only needs
to dominate 1-t, and the section areas are proportional to 1-t. -/
theorem rectangles_weighted {r s : ℝ → ℝ} (hr : Continuous r) (hs : Continuous s)
    (hrb : ∀ t ∈ heights, r t ∈ Icc 0 1) (hsb : ∀ t ∈ heights, s t ∈ Icc 0 1)
    (hprod : ∀ t ∈ heights, r t * s t = 1-t) :
    Weighted (uniform rectVolume (rectangles r s)) 3 (((1:ℝ)/3,0),0) := by
  let F := stretch r (fun _ => (0:ℝ))
  let J := stretch (fun p : ℝ × ℝ => s p.1) (fun _ => (0:ℝ))
  let ρ := ((beta 2).prod segmentLaw).map F
  have hf : Continuous F := stretch_cont hr continuous_const
  have hj : Continuous J := stretch_cont (hs.comp continuous_fst) continuous_const
  have hβ := beta_prob (d := 2) (by decide)
  have hseg : IsProbabilityMeasure segmentLaw := segment_body.prob volume
  have hp : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map hf.measurable.aemeasurable
  have hp' : IsProbabilityMeasure ((ρ.prod segmentLaw).map J) :=
    Measure.isProbabilityMeasure_map hj.measurable.aemeasurable
  have hc : IsCompact (strip r) := (isCompact_Icc.prod isCompact_Icc).image hf
  have hβ' : ∀ᵐ t ∂beta 2, t ∈ heights := (beta_ae 2).mono fun _ ht => Ioo_subset_Icc_self ht
  have hseg' : ∀ᵐ t ∂segmentLaw, t ∈ unitSegment := segment_body.support volume
  have ha : ∀ᵐ z ∂ρ, z ∈ strip r := band_support isCompact_Icc isCompact_Icc hβ' hseg' hr
  have he : Profile (volume.prod volume) (strip r) (fun p => s p.1) ρ := by
    apply beta_two_profile.extend isCompact_Icc segment_body hr hs
      (fun t ht => (hrb t ht).1) (fun t ht => (hsb t ht).1)
    intro t ht
    rw [Module.finrank_self,pow_one,mul_comm,hprod t ht]
  have he' : Profile rectVolume (rectangles r s) (fun _ => 1)
      ((ρ.prod segmentLaw).map J) := by
    apply he.extend hc segment_body (hs.comp continuous_fst) continuous_const
      (fun p hz => (hsb _ (strip_mem hz)).1) (fun _ _ => zero_le_one)
    intro p _
    simp [Module.finrank_self]
  rw [← he'.finish]
  have hb : Weighted (beta 2) 3 (1/3) := by
    have h : Weighted (beta 2) (2+1) (1 / (((2:ℕ):ℝ)+1)) :=
      height_weighted (d := 2) (by decide)
    rw [show (1:ℝ)/3 = 1 / (((2:ℕ):ℝ)+1) by norm_num]
    exact @h
  have hρ : Weighted ρ 3 ((1:ℝ)/3,0) := by
    apply Weighted.extend hb segment_weighted (by decide) isCompact_Icc isCompact_Icc hβ' hseg'
      hr hrb (-LinearMap.id) 1
    · intro t ht
      change 1 + -t ≤ r t
      rw [← sub_eq_add_neg,← hprod t ht]
      exact mul_le_of_le_one_right (hrb t ht).1 (hsb t ht).2
    · norm_num
  apply Weighted.extend hρ segment_weighted (by decide) hc isCompact_Icc ha hseg'
    (hs.comp continuous_fst) (fun p hz => hsb _ (strip_mem hz)) (-(LinearMap.fst ℝ ℝ ℝ)) 1
  · intro p hz
    change 1 + -p.1 ≤ s p.1
    rw [← sub_eq_add_neg,← hprod p.1 (strip_mem hz)]
    exact mul_le_of_le_one_left (hsb _ (strip_mem hz)).1 (hrb _ (strip_mem hz)).2
  · norm_num

end Wang
