import FreeVertices

noncomputable section
open MeasureTheory Set Filter Topology
open OMA.S_finance_convex_body_complete_mixability
namespace Wang
variable {d n : ℕ} {K : Set (V d)} {A : Finset (V d)} {g : V d → ℝ}

/-- A separating potential with a prescribed open set of zeros. -/
structure Gap (n : ℕ) (K : Set (V d)) (A : Finset (V d)) (g : V d → ℝ) : Prop where
  contact : ContactSet K A
  cont : Continuous g
  nn : ∀ x, 0 ≤ g x
  vanish : ∀ a ∈ A, ∀ᶠ x in 𝓝 a, g x = 0
  strict : ∀ x ∈ fixedSum n K (n • center K),
    (n:ℝ) * (∫ y, g y ∂uniformOn K) < ∑ i, g (x i)

theorem gap_of_failure (hk : IsConvexBody K) (hn : 0 < n)
    (hfail : ¬ CompletelyMixable n (uniformOn K)) :
    ∃ A g, Gap n K A g := by
  have hp := uniformOn_probability hk
  have hbad : ¬ ∀ f : V d → ℝ, Continuous f →
      ∃ x ∈ fixedSum n K (n • center K),
        ∑ i, f (x i) ≤ (n:ℝ) * ∫ y, f y ∂uniformOn K :=
    fun h => hfail ((exact_iff K hk n).mp (scalar_exact hk hn h))
  push Not at hbad
  obtain ⟨f,hf,h⟩ := hbad
  have hne : (fixedSum n K (n • center K)).Nonempty :=
    ⟨fun _ => center K, fun _ => center_mem hk,by simp⟩
  obtain ⟨p,hp',hmin⟩ := (fixedSum_compact hk.1 _).exists_isMinOn hne
    (show Continuous (fun x : Fin n → V d => ∑ i, f (x i)) from
      continuous_finsetSum _ fun i _ => hf.comp (continuous_apply i)).continuousOn
  let δ := ((∑ i, f (p i)) - n * ∫ y, f y ∂uniformOn K) / (2*n)
  have hδ : 0 < δ := div_pos (sub_pos.mpr (h p hp')) (by positivity)
  obtain ⟨A,hA,hsmall⟩ := small_on_vertices hk hf
  obtain ⟨L,b,hpos,hzero⟩ := hsmall δ hδ
  let u := fun x => f x + L x - b
  let g := fun x => max (u x - δ) 0
  have hu : Continuous u := (hf.add L.continuous).sub continuous_const
  have hg : Continuous g := (hu.sub continuous_const).max continuous_const
  refine ⟨A,g,hA,hg,fun _ => le_max_right _ _,?_,?_⟩
  · intro a ha
    have he : ∀ᶠ x in 𝓝 a, u x < δ :=
      hu.continuousAt.eventually_lt continuousAt_const (hzero a ha)
    exact he.mono fun x hx => max_eq_right (sub_nonpos.mpr hx.le)
  intro x hx
  have hle : (∫ y, g y ∂uniformOn K) ≤ ∫ y, u y ∂uniformOn K :=
    integral_mono_ae (int_on_body hk hg) (int_on_body hk hu)
      ((uniformOn_ae hk.1).mono fun y hy => max_le (sub_le_self _ hδ.le) (hpos y hy))
  have hl : ∑ i, (u (x i) - δ) ≤ ∑ i, g (x i) :=
    Finset.sum_le_sum fun i _ => le_max_left _ _
  have hL : ∑ i, L (x i) = (n:ℝ) * L (center K) := by
    rw [← map_sum,hx.2,map_nsmul,nsmul_eq_mul]
  have hmin' : ∑ i, f (p i) ≤ ∑ i, f (x i) := hmin hx
  have hmul : δ * (2*n) = (∑ i, f (p i)) - n * ∫ y, f y ∂uniformOn K :=
    div_mul_cancel₀ _ (by positivity)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n))
  apply lt_of_lt_of_le _ hl
  unfold u
  rw [affine_integral hk.1 (uniformOn_ae hk.1) hf]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,hL,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,center]
  linarith only [hmin',hmul,mul_pos hδ (show (0:ℝ) < n by positivity)]

lemma Gap.no_relaxed (hk : IsConvexBody K) (h : Gap n K A g)
    {ν : Measure (V d)} [IsProbabilityMeasure ν]
    (hdom : ν.restrict (A : Set (V d))ᶜ ≤ uniformOn K) :
    ¬ Joint (fixedSum n K (n • center K)) (fun _ => ν) := by
  rintro ⟨π,hπ,hx,hm⟩
  change ∀ i : Fin n, π.map (fun x => x i) = ν at hm
  have hi (i : Fin n) : Integrable g (π.map (fun x => x i)) := by
    have : IsProbabilityMeasure (π.map (fun x => x i)) := by rw [hm]; infer_instance
    refine int_on_support hk.1 ?_ h.cont
    rw [ae_map_iff (μ := π) (f := fun x => x i) (p := fun x => x ∈ K)
      (measurable_pi_apply i).aemeasurable hk.1.measurableSet]
    exact hx.mono fun _ ht => ht.1 i
  have hj (i) : Integrable (fun x => g (x i)) π :=
    (hi i).comp_measurable (measurable_pi_apply i)
  have he (i) : (∫ x, g (x i) ∂π) = ∫ y, g y ∂ν := by
    rw [← hm i,integral_map (measurable_pi_apply i).aemeasurable h.cont.aestronglyMeasurable]
  obtain ⟨x,hx',hle⟩ := sample_le hx (integrable_finsetSum _ fun i _ => hj i)
  apply (h.strict x hx').not_ge
  refine hle.trans ?_
  rw [integral_finsetSum _ (fun i _ => hj i)]
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  have hz : ∀ x ∉ (A : Set (V d))ᶜ, g x = 0 :=
    fun x hx => (h.vanish x (not_not.mp hx)).self_of_nhds
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := ν) hz]
  exact integral_mono_measure hdom (Eventually.of_forall h.nn) (int_on_body hk h.cont)

theorem gap_iff (hk : IsConvexBody K) (hn : 0 < n) :
    (¬ CompletelyMixable n (uniformOn K)) ↔ ∃ A g, Gap n K A g := by
  refine ⟨gap_of_failure hk hn,?_⟩
  rintro ⟨A,g,h⟩ hmix
  obtain ⟨ν,hν,hdom,hj⟩ := (free_vertices_iff hk hn).mpr hmix A h.contact
  exact h.no_relaxed hk hdom hj

end Wang
