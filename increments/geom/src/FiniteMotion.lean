import ConeBase

/-! Gluing finitely many measure-preserving changes of variables.
A one-to-one restriction on a conull set suffices. -/
noncomputable section
open MeasureTheory Set Filter
namespace Wang.Perimeter

variable {X I : Type} [MeasurableSpace X] {μ : Measure X}
  {A D G : Set X} {T : X → X}

lemma select_pieces (s : Finset I) (f : I → X → X) (hf : ∀ i, Measurable (f i))
    (R : X → X → Prop) (hr : ∀ i, MeasurableSet {x | R x (f i x)}) :
    ∃ T : X → X, Measurable T ∧ ∀ x, (∃ i ∈ s, R x (f i x)) →
      R x (T x) ∧ ∃ i ∈ s, T x = f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id,measurable_id,fun x h => by simp at h⟩
  | @insert i s _ ih =>
    obtain ⟨g,hg,h⟩ := ih
    refine ⟨fun x => if R x (f i x) then f i x else g x,Measurable.ite (hr i) (hf i) hg,?_⟩
    intro x hx
    dsimp only
    by_cases he : R x (f i x)
    · rw [if_pos he]
      exact ⟨he,i,Finset.mem_insert_self _ _,rfl⟩
    rw [if_neg he]
    obtain ⟨j,hj,hj'⟩ := hx
    have hj'' : j ∈ s := (Finset.mem_insert.mp hj).resolve_left fun h => he (h ▸ hj')
    obtain ⟨h₀,k,hk,heq⟩ := h x ⟨j,hj'',hj'⟩
    exact ⟨h₀,k,Finset.mem_insert_of_mem hk,heq⟩

variable [MeasurableEq X]

lemma pieces_image (s : Finset I) (f : I → X ≃ᵐ X) (hp : ∀ i, MeasurePreserving (f i) μ μ)
    (ht : Measurable T) (ha : MeasurableSet A) (hi : InjOn T A)
    (h : ∀ x ∈ A, ∃ i ∈ s, T x = f i x) : MeasurableSet (T '' A) ∧ μ (T '' A) = μ A := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty =>
    have he : A = ∅ := eq_empty_of_forall_notMem fun x hx => by simpa using h x hx
    simp [he]
  | @insert i s _ ih =>
    let B := {x | T x = f i x}
    have hb : MeasurableSet B := measurableSet_eq_fun ht (f i).measurable
    have he : T '' (A ∩ B) = f i '' (A ∩ B) := EqOn.image_eq fun _ hx => hx.2
    have h₁ : MeasurableSet (T '' (A ∩ B)) := he.symm ▸
      ((f i).measurableSet_image.mpr (ha.inter hb))
    have hm : μ (T '' (A ∩ B)) = μ (A ∩ B) := by
      have hh := (hp i).measure_preimage h₁.nullMeasurableSet
      rw [he,preimage_image_eq _ (f i).injective] at hh
      rw [he,hh]
    have h' (x) (hx : x ∈ A \ B) : ∃ j ∈ s, T x = f j x := by
      obtain ⟨j,hj,hj'⟩ := h x hx.1
      refine ⟨j,(Finset.mem_insert.mp hj).resolve_left ?_,hj'⟩
      exact fun h => hx.2 (show T x = f i x from h ▸ hj')
    obtain ⟨h₂,hm'⟩ := ih (ha.diff hb) (hi.mono sdiff_subset) h'
    have hd : Disjoint (T '' (A ∩ B)) (T '' (A \ B)) := by
      rw [disjoint_left]
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,heq⟩
      exact hy.2 ((hi hy.1 hx.1 heq).symm ▸ hx.2)
    have hd' : Disjoint (A ∩ B) (A \ B) :=
      disjoint_left.mpr fun _ hx hy => hy.2 hx.2
    have he' : T '' A = T '' (A ∩ B) ∪ T '' (A \ B) := by
      rw [← image_union,inter_union_sdiff]
    rw [he',measure_union hd h₂,hm,hm',← measure_union hd' (ha.diff hb),inter_union_sdiff]
    exact ⟨h₁.union h₂,rfl⟩

theorem finite_motion (s : Finset I) (f : I → X ≃ᵐ X) (hp : ∀ i, MeasurePreserving (f i) μ μ)
    (hd : MeasurableSet D) (hfin : μ D ≠ ⊤)
    (hg : MeasurableSet G) (hsub : G ⊆ D) (ha : ∀ᵐ x ∂μ.restrict D, x ∈ G)
    (R : X → X → Prop) (hr : ∀ i, MeasurableSet {x | R x (f i x)})
    (hc : ∀ x ∈ G, ∃ i ∈ s, R x (f i x))
    (hm : ∀ x ∈ G, ∀ y, R x y → y ∈ D)
    (hi : ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, R x z → R y z → x = y) :
    ∃ T : X → X, MeasurePreserving T (μ.restrict D) (μ.restrict D) ∧
      ∀ᵐ x ∂μ.restrict D, R x (T x) := by
  obtain ⟨T,ht,hT⟩ := select_pieces s (fun i => f i) (fun i => (f i).measurable) R hr
  have hs (x) (hx : x ∈ G) := hT x (hc x hx)
  have hh : ∀ᵐ x ∂μ, ∀ i ∈ s, f i x ∈ D → f i x ∈ G := by
    apply (eventually_all_finite s.finite_toSet).mpr
    intro i _
    exact (hp i).quasiMeasurePreserving.ae ((ae_restrict_iff' hd).mp ha)
  let B := G ∩ T ⁻¹' G
  have hb : MeasurableSet B := hg.inter (ht hg)
  have hB : ∀ᵐ x ∂μ.restrict D, x ∈ B := by
    filter_upwards [ha,ae_restrict_of_ae hh] with x hx he
    obtain ⟨h₀,i,hi',ht'⟩ := hs x hx
    exact ⟨hx,show T x ∈ G by rw [ht']; exact he i hi' (ht' ▸ hm x hx _ h₀)⟩
  have heq : B =ᵐ[μ] D := by
    filter_upwards [(ae_restrict_iff' hd).mp hB] with x hx
    exact propext ⟨fun (h : x ∈ B) => hsub h.1,hx⟩
  have hinj : InjOn T B := by
    intro x hx y hy he
    exact hi x hx.1 y hy.1 (T x) hx.2 (hs x hx.1).1 (he.symm ▸ (hs y hy.1).1)
  refine ⟨T,⟨ht,?_⟩,ha.mono fun x hx => (hs x hx).1⟩
  have : IsFiniteMeasure (μ.restrict D) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
  apply Measure.eq_of_le_of_measure_univ_eq
  · apply Measure.le_iff.mpr
    intro S hS
    rw [Measure.map_apply ht hS,← Measure.restrict_congr_set heq,
      Measure.restrict_apply (ht hS),Measure.restrict_apply hS]
    have hm' := (pieces_image s f hp ht ((ht hS).inter hb) (hinj.mono inter_subset_right)
      (fun _ hx => (hs _ hx.2.1).2)).2
    rw [← hm',show μ (S ∩ B) = μ (S ∩ D) by
      apply measure_congr
      filter_upwards [heq] with x hx
      exact propext (and_congr_right fun _ => Iff.of_eq hx)]
    apply measure_mono
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨hx.1,hsub hx.2.2⟩
  · rw [Measure.map_apply ht MeasurableSet.univ,preimage_univ]

end Wang.Perimeter
