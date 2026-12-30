import Weighted

/-!
A criterion for homothetic sections with a variable centre. The parameter
law need not be uniform. Each conditional length multiplies the original
weight, and the centres of the sections must balance across rows.
-/

noncomputable section
open MeasureTheory Set Filter
namespace Wang

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G]
    [BorelSpace G] [SecondCountableTopology G] {m n : ℕ}

/-- The common underlying fibre is allowed to have nonzero mean. -/
def stretch (r : G → ℝ) (u : G → E) (p : G × E) : G × E :=
  (p.1, u p.1 + r p.1 • p.2)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [NormedSpace ℝ G] in
lemma stretch_cont {r : G → ℝ} {u : G → E} (hr : Continuous r) (hu : Continuous u) :
    Continuous (stretch r u) :=
  continuous_fst.prodMk ((hu.comp continuous_fst).add
    ((hr.comp continuous_fst).smul continuous_snd))

theorem section_joint {μ : Measure E} [IsProbabilityMeasure μ]
    {η : Measure G} [IsProbabilityMeasure η]
    {A : Set G} {K : Set E} (ha : IsCompact A) (hk : IsCompact K)
    (ha' : ∀ᵐ z ∂η, z ∈ A) (hk' : ∀ᵐ x ∂μ, x ∈ K)
    {c : E} (hm : Weighted μ m c) {r : G → ℝ} {u : G → E}
    (hr : Continuous r) (hu : Continuous u)
    {w : Fin n → ℝ} {s : G} {b : E}
    (h : Joint {z : Fin n → G |
       (∑ i, w i • z i) = s ∧
       (∑ i, w i • (u (z i) + r (z i) • c)) = b ∧
       ∃ T : ℝ, 0 < T ∧ (∀ i, w i * r (z i) ∈ Icc 0 T) ∧
          (∑ i, w i * r (z i)) = (m:ℝ) * T} (fun _ => η)) :
    Joint (level w (s,b)) (fun _ => (η.prod μ).map (stretch r u)) := by
  obtain ⟨ρ,hρ,hz,hmarg⟩ := h
  let S := stretch r u '' (A ×ˢ K)
  let C := {x : Fin n → G × E | ∀ i, x i ∈ S} ∩ level w (s,b)
  have hf := stretch_cont hr hu
  have hc : IsCompact C :=
    (isCompact_pi_infinite fun _ : Fin n => (ha.prod hk).image hf).inter_right
      (level_closed _ _)
  have hz' : ∀ᵐ z ∂ρ, ∀ i, z i ∈ A := by
    apply ae_all_iff.mpr
    intro i
    apply ae_of_ae_map (measurable_pi_apply i).aemeasurable
    rwa [hmarg]
  suffices H : Joint C (fun _ => (η.prod μ).map (stretch r u)) by
    obtain ⟨π,hπ,hC,he⟩ := H
    exact ⟨π,hπ,hC.mono fun _ hx => hx.2,he⟩
  apply joint_fibers hc ρ (fun _ => η) hmarg (fun _ => μ)
    (fun _ => stretch r u) (fun _ => hf.measurable)
  filter_upwards [hz,hz'] with z hz haZ
  obtain ⟨hs,hb,T,ht,hw,he⟩ := hz
  let v := fun i => w i * r (z i)
  obtain ⟨σ,hσ,hσs,hσm⟩ := hm v T ht hw he
  have hx : ∀ᵐ x ∂σ, ∀ i, x i ∈ K := by
    apply ae_all_iff.mpr
    intro i
    apply ae_of_ae_map (measurable_pi_apply i).aemeasurable
    rwa [hσm]
  have hlocal : Joint ({x | ∀ i, x i ∈ K} ∩ level v ((∑ i, v i) • c)) (fun _ => μ) :=
    ⟨σ,hσ,hx.and hσs,hσm⟩
  apply hlocal.push (fun i y => stretch r u (z i,y))
    (fun i => hf.measurable.comp (measurable_const.prodMk measurable_id)) hc.measurableSet
  rintro x ⟨hx,hv⟩
  refine ⟨fun i => ⟨(z i, x i), ⟨haZ i,hx i⟩,rfl⟩, ?_⟩
  change ∑ i, w i • (z i, u (z i) + r (z i) • x i) = (s,b)
  apply Prod.ext
  · rw [Prod.fst_sum]
    exact hs
  · rw [Prod.snd_sum]
    change (∑ i, w i • (u (z i) + r (z i) • x i)) = b
    change (∑ i, v i • x i) = (∑ i, v i) • c at hv
    simp only [smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul] at hb ⊢
    rw [show ∑ i, (w i * r (z i)) • x i = (∑ i, w i * r (z i)) • c from hv]
    exact hb

end Wang
