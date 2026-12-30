import RadialAverage

/-! Compact radial disintegration, including at a vertex.
The polar variable is obtained from a compact moment problem.
The radial derivative identifies its law without selecting rays. -/
noncomputable section
open MeasureTheory Set Filter Topology SimplexCone
open scoped ENNReal Pointwise
namespace Wang.Radial

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

def mulRay (p : ℝ × E) := p.1 • p.2

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma mulRay_cont : Continuous (mulRay (E := E)) := continuous_fst.smul continuous_snd

structure Polar (d : ℕ) (K : Set E) (μ ν : Measure E) : Prop where
  prob : IsProbabilityMeasure ν
  inside : ∀ᵐ x ∂ν, x ∈ K
  law : ((radius d).prod ν).map mulRay = μ

variable {K : Set E} {μ ν : Measure E}

lemma Polar.eq (hp : Polar d K μ ν) (hd : 0 < d) (f : Test E) :
    (∫ x, f x ∂μ) = ∫ x, mean hd f x ∂ν := by
  have := hp.prob
  have := radius_prob hd
  rw [← hp.law,integral_map mulRay_cont.measurable.aemeasurable f.continuous.aestronglyMeasurable,
    integral_prod_symm _ (pull_int _ f mulRay_cont)]
  rfl

theorem Polar.limit (hp : Polar d K μ ν) (hd : 0 < d) (f : Test E) :
    Tendsto (fun s : ℝ =>
      ((∫ x, f x ∂μ) - s^d * ∫ x, f (s • x) ∂μ) / (1-s))
      (𝓝[<] 1) (𝓝 ((d:ℝ)*∫ x, f x ∂ν)) := by
  have := hp.prob
  apply (edge_limit hd ν f).congr'
  filter_upwards with s
  let g := BoundedContinuousFunction.ofNormedAddCommGroup (fun x : E => f (s • x))
    (f.continuous.comp (by fun_prop)) ‖f‖ (fun _ => f.norm_coe_le_norm _)
  have he : (∫ x, f (s • x) ∂μ) = ∫ x, mean hd f (s • x) ∂ν := by
    refine (hp.eq hd g).trans ?_
    apply integral_congr_ae
    filter_upwards with x
    rw [mean_apply,mean_apply]
    apply integral_congr_ae
    filter_upwards with r
    exact congrArg f (smul_comm s r x)
  rw [he,hp.eq hd f]

lemma realize (hk : IsCompact K) (hd : 0 < d) [IsProbabilityMeasure μ]
    (h : ∀ f : Test E, ∃ x ∈ K, mean hd f x ≤ ∫ y, f y ∂μ) :
    ∃ ν, Polar d K μ ν := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let T (f : Test E) : Test K := BoundedContinuousFunction.mkOfCompact
    ⟨fun x : K => mean hd f x.val,(mean hd f).continuous.comp continuous_subtype_val⟩
  let b (f : Test E) := ∫ y, f y ∂μ
  have ht (s : Finset (Test E)) (a : ↥s → ℝ) :
      ∃ x : K, ∑ j : ↥s, a j * T j.val x ≤ ∑ j : ↥s, a j * b j.val := by
    have := radius_prob hd
    let f : Test E := ∑ j : ↥s, a j • j.val
    obtain ⟨x,hx,hv⟩ := h f
    refine ⟨⟨x,hx⟩,?_⟩
    have he {A : Type} [MetricSpace A] [MeasurableSpace A] [BorelSpace A]
        (ρ : Measure A) [IsFiniteMeasure ρ] (u : A → E) (hu : Continuous u) :
        (∫ y, f (u y) ∂ρ) = ∑ j : ↥s, a j * ∫ y, j.val (u y) ∂ρ := by
      simp only [f,BoundedContinuousFunction.sum_apply,BoundedContinuousFunction.smul_apply,
        smul_eq_mul]
      rw [integral_finsetSum _ (fun j _ => (pull_int ρ j.val hu).const_mul (a j))]
      simp only [integral_const_mul]
    have he1 := he (radius d) (fun r => r • x) (by fun_prop)
    have he2 := he μ id continuous_id
    change (∑ j : ↥s, a j * ∫ r, j.val (r • x) ∂radius d) ≤
      ∑ j : ↥s, a j * ∫ y, j.val (id y) ∂μ
    rw [← he1,← he2]
    exact hv
  obtain ⟨p,hp⟩ := FinanceMoment.simultaneous T b ht
  let ν := (p : Measure K).map (Subtype.val : K → E)
  have hν : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable
  refine ⟨ν,hν,?_,?_⟩
  · apply (ae_map_iff measurable_subtype_coe.aemeasurable hk.measurableSet).mpr
    exact Eventually.of_forall fun x => x.property
  have := radius_prob hd
  have : IsProbabilityMeasure (((radius d).prod ν).map mulRay) :=
    Measure.isProbabilityMeasure_map mulRay_cont.measurable.aemeasurable
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map mulRay_cont.measurable.aemeasurable f.continuous.aestronglyMeasurable,
    integral_prod_symm _ (pull_int _ f mulRay_cont)]
  change (∫ x, mean hd f x ∂(p : Measure K).map (Subtype.val : K → E)) = _
  rw [integral_map measurable_subtype_coe.aemeasurable
    (mean hd f).continuous.aestronglyMeasurable]
  exact hp f

variable [FiniteDimensional ℝ E]

omit [SecondCountableTopology E] in
lemma scaled (M : Measure E) [M.IsAddHaarMeasure] (hk : IsCompact K)
    (hr : Module.finrank ℝ E = d) {s : ℝ} (hs : 0 ≤ s) :
    ENNReal.ofReal (s ^ d) • (M.restrict K).map (fun x => s • x) =
      M.restrict ((fun x => s • x) '' K) := by
  have hc : Continuous fun x : E => s • x := by fun_prop
  ext S hS
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply hc.measurable hS,
    Measure.restrict_apply' hk.measurableSet,Measure.restrict_apply' (hk.image hc).measurableSet,
    inter_comm S,← image_inter_preimage,inter_comm K,image_smul,
    Measure.addHaar_smul_of_nonneg M hs,hr]

omit [SecondCountableTopology E] in
lemma slope_nonneg (M : Measure E) [M.IsAddHaarMeasure] (hk : IsCompact K)
    (hv : Convex ℝ K) (h0 : (0:E) ∈ K) (hr : Module.finrank ℝ E = d)
    (g : Test E) (hg : ∀ x ∈ K, 0 ≤ g x) {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) :
    0 ≤ ((∫ x, g x ∂uniform M K) - s^d * ∫ x, g (s • x) ∂uniform M K) / (1-s) := by
  have hsub : (fun x => s • x) '' K ⊆ K := by
    rintro _ ⟨x,hx,rfl⟩
    simpa using hv h0 hx (sub_nonneg.mpr hs.2.le) hs.1 (sub_add_cancel _ _)
  have hle := setIntegral_mono_set (g.continuous.continuousOn.integrableOn_compact
    (μ := M) hk) ((ae_restrict_mem hk.measurableSet).mono (fun x hx => hg x hx))
    (Eventually.of_forall fun _ hx => hsub hx)
  change (∫ x in (fun x => s • x) '' K, g x ∂M) ≤ _ at hle
  rw [← scaled M hk hr hs.1,integral_smul_measure,ENNReal.toReal_ofReal (pow_nonneg hs.1 _),
    smul_eq_mul,integral_map (by fun_prop) g.continuous.aestronglyMeasurable] at hle
  apply div_nonneg _ (sub_nonneg.mpr hs.2.le)
  rw [uniform,integral_smul_measure,integral_smul_measure,smul_eq_mul,smul_eq_mul,
    mul_left_comm (s^d)]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hle ENNReal.toReal_nonneg)

theorem polar_exists (M : Measure E) [M.IsAddHaarMeasure] (hk : IsCompact K)
    (hv : Convex ℝ K) (h0 : (0:E) ∈ K) (hr : Module.finrank ℝ E = d) (hd : 0 < d)
    [IsProbabilityMeasure (uniform M K)] : ∃ ν, Polar d K (uniform M K) ν := by
  apply realize hk hd
  intro f
  have := radius_prob hd
  obtain ⟨x,hx,hmin⟩ := hk.exists_isMinOn ⟨0,h0⟩ (mean hd f).continuous.continuousOn
  refine ⟨x,hx,?_⟩
  let a := mean hd f x
  let g : Test E := f - BoundedContinuousFunction.const E a
  have hg (y : E) : mean hd g y = mean hd f y - a := by
    change (∫ r, (f (r • y) - a) ∂radius d) = _
    rw [integral_sub (pull_int _ f (show Continuous fun r : ℝ => r • y by fun_prop))
      (integrable_const _),integral_const,probReal_univ,one_smul]
    rfl
  have hnonneg : ∀ y ∈ K, 0 ≤ mean hd g y := fun y hy => by
    rw [hg]
    exact sub_nonneg.mpr (hmin hy)
  have ht : ∀ᶠ s in 𝓝[<] (1:ℝ), s ∈ Ico (0:ℝ) 1 :=
    (show ∀ᶠ s in 𝓝[<] (1:ℝ), s ∈ Ioo (0:ℝ) 1 from Ioo_mem_nhdsLT zero_lt_one).mono fun _ hs => ⟨hs.1.le,hs.2⟩
  have hm := ge_of_tendsto (edge_limit hd (uniform M K) g)
    (ht.mono fun _ hs => slope_nonneg M hk hv h0 hr _ hnonneg hs)
  have h' := nonneg_of_mul_nonneg_right hm (Nat.cast_pos.mpr hd)
  change 0 ≤ ∫ y, (f y - a) ∂uniform M K at h'
  rw [integral_sub (f.integrable _) (integrable_const _),integral_const,probReal_univ,
    one_smul] at h'
  exact sub_nonneg.mp h'

end Wang.Radial
