import FiniteReduction
import Mathlib.Analysis.Convex.Measure

/-! Converting between the pointwise realization formulation in ordinary
coordinates and the joint law in Euclidean coordinates. No external
analytic estimate is used in this equivalence. -/
noncomputable section
open MeasureTheory Set Filter Topology SimplexCone
open OMA.S_finance_convex_body_complete_mixability
open scoped ENNReal
namespace Wang.Pointwise

variable {d n : ℕ}

def absoluteLaw (K : Set (Vec d)) : Measure K :=
  (volume K)⁻¹ • (volume : Measure (Vec d)).comap (Subtype.val : K → Vec d)

def centroid (K : Set (Vec d)) (j : Fin d) : ℝ :=
  ∫ x : K, x.val j ∂absoluteLaw K

/-- The pointwise conclusion with one common sample space, including
membership on every sample, as in Fang and Wu, realization9000. -/
def Realizes (n : ℕ) (K : Set (Vec d)) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : Fin n → Ω → Fin d → ℝ),
    IsProbabilityMeasure P ∧
    (∀ i, Measurable (X i) ∧ (∀ ω, X i ω ∈ K) ∧
      P.map (X i) = (volume K)⁻¹ • volume.restrict K) ∧
    ∀ ω, (∑ i, X i ω) = (n:ℝ) • centroid K

def AllPointwise (d n : ℕ) : Prop :=
  ∀ K : Set (Vec d), IsCompact K → Convex ℝ K → 0 < volume K → Realizes n K

lemma positive_body {K : Set (Vec d)} (hc : IsCompact K) (hv : Convex ℝ K)
    (hp : 0 < volume K) : Body K := by
  refine ⟨hc,hv,?_⟩
  by_contra hn
  exact hp.ne' (measure_mono_null (show K ⊆ frontier K from fun x hx =>
    ⟨subset_closure hx,fun hh => hn ⟨x,hh⟩⟩) (hv.addHaar_frontier volume))

lemma body_positive {K : Set (Vec d)} (hk : Body K) : 0 < volume K :=
  (isOpen_interior.measure_pos volume hk.2.2).trans_le (measure_mono interior_subset)

lemma map_absolute {K : Set (Vec d)} (hc : IsCompact K) :
    (absoluteLaw K).map (Subtype.val : K → Vec d) = uniform volume K := by
  rw [absoluteLaw,Measure.map_smul,map_comap_subtype_coe hc.measurableSet]
  rfl

lemma integral_id {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
    [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    [SecondCountableTopology E] {K : Set E} (hk : Body K) :
    Integrable (fun x => x) (uniform volume K) := by
  have := hk.prob volume
  have hi := (show Continuous (fun x : E => x) from continuous_id).continuousOn.integrableOn_compact
    (μ := uniform volume K) hk.1
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem (hk.support volume)] at hi

lemma centroid_integral {K : Set (Vec d)} (hk : Body K) :
    centroid K = ∫ x, x ∂uniform volume K := by
  funext j
  let L : Vec d →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have he : (∫ x, L x ∂uniform volume K) = L (∫ x, x ∂uniform volume K) :=
    L.integral_comp_comm (integral_id hk)
  refine Eq.trans ?_ he
  rw [← map_absolute hk.1,integral_map measurable_subtype_coe.aemeasurable
    L.continuous.aestronglyMeasurable]
  rfl

lemma centroid_image {K : Set (V d)} (hk : IsConvexBody K) (e : V d ≃L[ℝ] Vec d) :
    centroid (e '' K) = e (center K) := by
  rw [centroid_integral ((show Body K from hk).image e),
    ← uniform_image (show Body K from hk) volume volume e,
    integral_map e.continuous.measurable.aemeasurable
      (show Continuous (fun x : Vec d => x) from continuous_id).aestronglyMeasurable]
  exact e.toContinuousLinearMap.integral_comp_comm (id_int hk)

lemma subtype_law {X : Type} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
    {S : Set X} (hs : MeasurableSet S) (ha : ∀ᵐ x ∂π, x ∈ S) :
    ∃ ρ : Measure S, IsProbabilityMeasure ρ ∧ ρ.map (Subtype.val : S → X) = π := by
  let μ := π.comap (Subtype.val : S → X)
  have he : μ.map (Subtype.val : S → X) = π := by
    unfold μ
    rw [map_comap_subtype_coe hs,Measure.restrict_eq_self_of_ae_mem ha]
  refine ⟨μ,⟨?_⟩,he⟩
  have ht := congrArg (fun m : Measure X => m univ) he
  change μ.map (Subtype.val : S → X) univ = π univ at ht
  rwa [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ,measure_univ (μ := π)] at ht

theorem exact_to_pointwise {K : Set (V d)} (hk : IsConvexBody K)
    (e : V d ≃L[ℝ] Vec d) (h : Exact n K) : Realizes n (e '' K) := by
  obtain ⟨π,hπ,hm,hs⟩ := h
  let S := fixedSum n K (n • center K)
  have hx (i : Fin n) : ∀ᵐ x ∂π, x i ∈ K := by
    apply ae_of_ae_map (measurable_pi_apply i).aemeasurable
    rw [hm]
    exact uniformOn_ae hk.1
  have he : ∀ᵐ x ∂π, x ∈ S := ((ae_all_iff.mpr hx).and hs).mono fun _ hh => ⟨hh.1,hh.2⟩
  obtain ⟨ρ,hρ,hr⟩ := subtype_law (fixedSum_compact hk.1 _).measurableSet he
  let Y := fun i (x : S) => e (x.val i)
  refine ⟨S,inferInstance,ρ,Y,hρ,fun i => ⟨?_,?_,?_⟩,?_⟩
  · exact e.continuous.measurable.comp ((measurable_pi_apply _).comp measurable_subtype_coe)
  · exact fun x => mem_image_of_mem e (x.property.1 i)
  · change ρ.map (e ∘ (fun p : Fin n → V d => p i) ∘ (Subtype.val : S → _)) =
      uniform volume (e '' K)
    rw [← uniform_image (show Body K from hk) volume volume e,← Measure.map_map
      e.continuous.measurable ((measurable_pi_apply i).comp measurable_subtype_coe),
      ← Measure.map_map (measurable_pi_apply i) measurable_subtype_coe,hr,hm]
    rfl
  intro x
  change (∑ i, e (x.val i)) = _
  rw [← map_sum,x.property.2,centroid_image hk e,map_nsmul,Nat.cast_smul_eq_nsmul]

theorem pointwise_to_exact {K : Set (V d)} (hk : IsConvexBody K)
    (e : V d ≃L[ℝ] Vec d) (h : Realizes n (e '' K)) : Exact n K := by
  obtain ⟨Ω,m,P,X,hP,hx,hs⟩ := h
  let G (ω : Ω) (i : Fin n) := e.symm (X i ω)
  have hg : Measurable G := measurable_pi_lambda _ fun i =>
    e.symm.continuous.measurable.comp (hx i).1
  refine ⟨P.map G,Measure.isProbabilityMeasure_map hg.aemeasurable,fun i => ?_,?_⟩
  · have he : P.map (X i) = uniform volume (e '' K) := (hx i).2.2
    rw [← uniform_image (show Body K from hk) volume volume e] at he
    rw [Measure.map_map (measurable_pi_apply i) hg]
    change P.map (e.symm ∘ X i) = _
    rw [← Measure.map_map e.symm.continuous.measurable (hx i).1,he,
      Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
      show e.symm ∘ e = id from funext e.symm_apply_apply,Measure.map_id]
    rfl
  · have hc : IsClosed {x : Fin n → V d | ∑ i, x i = n • center K} :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    apply (ae_map_iff hg.aemeasurable hc.measurableSet).mpr
    apply Eventually.of_forall
    intro ω
    change (∑ i, e.symm (X i ω)) = n • center K
    rw [← map_sum,hs,centroid_image hk e,Nat.cast_smul_eq_nsmul,map_nsmul,e.symm_apply_apply]

theorem endpoint_iff (d n : ℕ) :
    AllPointwise d n ↔ ∀ K : Set (V d), IsConvexBody K → CompletelyMixable n (uniformOn K) := by
  let e : V d ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  constructor
  · intro h K hk
    have hb := (show Body K from hk).image e
    exact (exact_iff K hk n).mp (pointwise_to_exact hk e (h _ hb.1 hb.2.1 (body_positive hb)))
  · intro h K hc hv hp
    have hk : IsConvexBody (e.symm '' K) := (positive_body hc hv hp).image e.symm
    have ht := exact_to_pointwise hk e ((exact_iff _ hk _).mpr (h _ hk))
    simpa only [image_image,e.apply_symm_apply,image_id'] using ht

theorem threshold_iff (D : ℕ) :
    (∀ d ≥ D, AllPointwise d (d+1)) ↔
      ∀ (d : ℕ) (K : Set (V d)), D ≤ d → IsConvexBody K →
        CompletelyMixable (d+1) (uniformOn K) :=
  ⟨fun h d K hd hk => (endpoint_iff d _).mp (h d hd) K hk,
    fun h d hd => (endpoint_iff d _).mpr fun K => h d K hd⟩

end Wang.Pointwise
