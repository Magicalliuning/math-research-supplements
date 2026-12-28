import ConeBase

/- A barycentric law is determined by the volumes of its translated sub-simplices. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace SimplexCone

abbrev Vec (m : ℕ) := Fin m → ℝ
abbrev Δ (m : ℕ) := stdSimplex ℝ (Fin m)

variable {m : ℕ}

structure Law (μ : Measure (Vec m)) : Prop where
  prob : IsProbabilityMeasure μ
  support : ∀ᵐ x ∂μ, x ∈ Δ m
  tail : ∀ a : Vec m, 0 ≤ a → ∑ j, a j ≤ 1 →
    μ.real (Ici a) = (1 - ∑ j, a j) ^ (m-1)

lemma mem_unit {x : Vec m} (hx : x ∈ Δ m) (i : Fin m) : x i ∈ Icc (0:ℝ) 1 :=
  ⟨hx.1 i, (stdSimplex_subset_Icc ℝ hx).2 i⟩

lemma simplex_integrable {μ : Measure (Vec m)} (hμ : Law μ) {f : Vec m → ℝ}
    (hf : Continuous f) : Integrable f μ := by
  have := hμ.prob
  have hi := hf.continuousOn.integrableOn_compact (isCompact_stdSimplex ℝ (Fin m)) (μ := μ)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ.support] at hi

lemma ext_orthants (μ ν : Measure (Vec m)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ a : Vec m, μ (Ici a) = ν (Ici a)) : μ = ν := by
  have span : IsCountablySpanning (range (Ici : ℝ → Set ℝ)) := by
    refine ⟨fun n => Ici (-(n:ℝ)), fun n => mem_range_self _, eq_univ_of_forall ?_⟩
    intro x
    obtain ⟨n,hn⟩ := exists_nat_gt (-x)
    exact mem_iUnion.mpr ⟨n, show -(n:ℝ) ≤ x by linarith⟩
  let C (i : Fin m) := range (Ici : ℝ → Set ℝ)
  apply ext_of_generate_finite (univ.pi '' univ.pi C)
    (generateFrom_eq_pi (fun _ => (borel_eq_generateFrom_Ici ℝ).symm)
      (fun _ => span)).symm (IsPiSystem.pi (fun _ => isPiSystem_Ici)) _ (by simp)
  rintro _ ⟨s,hs,rfl⟩
  have he (i) : ∃ x : ℝ, Ici x = s i := hs i (mem_univ i)
  choose a ha using he
  rw [← funext ha, pi_univ_Ici, h]

lemma Law.vanish {μ : Measure (Vec m)} (h : Law μ) {a : Vec m}
    (ha : 1 < ∑ j, a j) : μ (Ici a) = 0 := by
  apply ae_eq_empty.mp
  filter_upwards [h.support] with x hx
  apply propext
  refine iff_of_false (fun (ha' : a ≤ x) => ?_) (notMem_empty x)
  exact ha.not_ge ((Finset.sum_le_sum (fun i _ => ha' i)).trans_eq hx.2)

lemma Law.ext {μ ν : Measure (Vec m)} (h : Law μ) (g : Law ν) : μ = ν := by
  have := h.prob
  have := g.prob
  apply ext_orthants
  intro a
  have clip {ρ : Measure (Vec m)} (u : Law ρ) : ρ (Ici a) = ρ (Ici (a ⊔ 0)) := by
    apply measure_congr
    filter_upwards [u.support] with x hx
    change (a ≤ x) = (a ⊔ 0 ≤ x)
    exact propext (sup_le_iff.trans (and_iff_left (show (0 : Vec m) ≤ x from hx.1))).symm
  rw [clip h, clip g]
  rcases le_or_gt (∑ j, (a ⊔ 0) j) 1 with ha | ha
  · apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    exact (h.tail _ le_sup_right ha).trans (g.tail _ le_sup_right ha).symm
  · rw [h.vanish ha, g.vanish ha]

lemma map_real {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {f : X → Y} (hf : Measurable f) {s : Set Y} (hs : MeasurableSet s) :
    (μ.map f).real s = μ.real (f ⁻¹' s) := by
  simp only [Measure.real, Measure.map_apply hf hs]

lemma Law.perm {μ : Measure (Vec m)} (h : Law μ) (e : Equiv.Perm (Fin m)) :
    μ.map (fun x i => x (e i)) = μ := by
  let f := fun (x : Vec m) i => x (e i)
  have hf : Measurable f := measurable_pi_lambda _ fun i => measurable_pi_apply _
  have := h.prob
  apply Law.ext _ h
  refine ⟨Measure.isProbabilityMeasure_map hf.aemeasurable, ?_, ?_⟩
  · apply (ae_map_iff hf.aemeasurable (isCompact_stdSimplex ℝ (Fin m)).measurableSet).mpr
    filter_upwards [h.support] with x hx
    exact ⟨fun i => hx.1 _, (Equiv.sum_comp e x).trans hx.2⟩
  · intro a ha hs
    have eqa : f ⁻¹' Ici a = Ici (fun i => a (e.symm i)) := by
      ext x
      change (∀ i, a i ≤ x (e i)) ↔ (∀ i, a (e.symm i) ≤ x i)
      exact ⟨fun hh i => by simpa using hh (e.symm i), fun hh i => by simpa using hh (e i)⟩
    rw [map_real hf measurableSet_Ici, eqa, h.tail (fun i => a (e.symm i)) (fun i => ha (e.symm i)) (by
      rw [Equiv.sum_comp e.symm a]; exact hs), Equiv.sum_comp e.symm a]

end SimplexCone
