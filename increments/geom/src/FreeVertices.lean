import Budget

/-!
For a simplex of contact points containing the centroid, allow arbitrary
atomic mass on its vertices. Only the mass elsewhere needs to be paid
from the given continuous marginal.
-/

noncomputable section
open MeasureTheory Set Filter
open OMA.S_finance_convex_body_complete_mixability
namespace Wang

variable {d n : ℕ} {K : Set (V d)}

structure ContactSet (K : Set (V d)) (A : Finset (V d)) : Prop where
  inside : (A : Set (V d)) ⊆ K
  span : center K ∈ convexHull ℝ (A : Set (V d))
  independent : AffineIndependent ℝ ((↑) : A → V d)
  card : A.card ≤ d+1

theorem small_on_vertices (hk : IsConvexBody K)
    {f : V d → ℝ} (hf : Continuous f) :
    ∃ A : Finset (V d), ContactSet K A ∧
      ∀ ε : ℝ, 0 < ε → ∃ (L : V d →L[ℝ] ℝ) (b : ℝ),
        (∀ x ∈ K, 0 ≤ f x + L x - b) ∧ ∀ x ∈ A, f x + L x - b < ε := by
  classical
  obtain ⟨z,w,hz,hw,hc,h⟩ := fixed_contacts hk.1 (center_mem hk) hf
  let I := Finset.univ.filter fun i => 0 < w i
  have hsum : ∑ i ∈ I, w i = 1 := by
    refine Eq.trans (Finset.sum_filter_of_ne ?_) hw.2
    intro i _ hi
    exact (hw.1 i).lt_of_ne hi.symm
  have hvec : ∑ i ∈ I, w i • z i = center K := by
    refine Eq.trans (Finset.sum_filter_of_ne ?_) hc
    intro i _ hi
    exact (hw.1 i).lt_of_ne fun he => hi (by rw [← he,zero_smul])
  have hne : I.Nonempty := by
    by_contra! he
    simp [he] at hsum
  obtain ⟨k,hk',hlow⟩ := I.exists_min_image w hne
  have hpos : 0 < w k := (Finset.mem_filter.mp hk').2
  let B := z '' (I : Set (Fin (d+2)))
  have hB : center K ∈ convexHull ℝ B := by
    rw [← hvec]
    exact (convex_convexHull ℝ B).sum_mem (fun i _ => hw.1 i) hsum
      (fun i hi => subset_convexHull ℝ _ ⟨i,hi,rfl⟩)
  let A := Caratheodory.minCardFinsetOfMemConvexHull hB
  have ha : (A : Set (V d)) ⊆ B := Caratheodory.minCardFinsetOfMemConvexHull_subseteq hB
  have hi : AffineIndependent ℝ ((↑) : A → V d) :=
    Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull hB
  have hcard := hi.card_le_finrank_succ.trans
    (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  rw [Fintype.card_coe,finrank_euclideanSpace_fin] at hcard
  refine ⟨A,⟨ha.trans ?_,Caratheodory.mem_minCardFinsetOfMemConvexHull hB,hi,hcard⟩,?_⟩
  · rintro _ ⟨i,_,rfl⟩
    exact hz i
  intro ε hε
  obtain ⟨L,b,hg,hs⟩ := h (w k * ε) (mul_pos hpos hε)
  refine ⟨L,b,hg,?_⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := ha hx
  have hle := Finset.single_le_sum (f := fun j => w j * (f (z j) + L (z j) - b))
    (fun j _ => mul_nonneg (hw.1 j) (hg _ (hz j))) (Finset.mem_univ i)
  exact lt_of_mul_lt_mul_left (((mul_le_mul_of_nonneg_right
    (hlow i hi) (hg _ (hz i))).trans hle).trans_lt hs) hpos.le

def FreeVertices (n : ℕ) (K : Set (V d)) : Prop :=
  ∀ A : Finset (V d), ContactSet K A →
    ∃ ν : Measure (V d), IsProbabilityMeasure ν ∧
      ν.restrict (A : Set (V d))ᶜ ≤ uniformOn K ∧
      Joint (fixedSum n K (n • center K)) (fun _ => ν)

lemma int_on_support {μ : Measure (V d)} [IsProbabilityMeasure μ]
    (hk : IsCompact K) (hs : ∀ᵐ x ∂μ, x ∈ K)
    {E : Type} [NormedAddCommGroup E] {f : V d → E} (hf : Continuous f) :
    Integrable f μ := by
  have hi : Integrable f (μ.restrict K) := ContinuousOn.integrableOn_compact hk hf.continuousOn
  rwa [Measure.restrict_eq_self_of_ae_mem hs] at hi

lemma affine_integral {μ : Measure (V d)} [IsProbabilityMeasure μ]
    (hk : IsCompact K) (hs : ∀ᵐ x ∂μ, x ∈ K)
    {f : V d → ℝ} (hf : Continuous f) (L : V d →L[ℝ] ℝ) (b : ℝ) :
    (∫ x, (f x + L x - b) ∂μ) = (∫ x, f x ∂μ) + L (∫ x, x ∂μ) - b := by
  have hid : Integrable (fun x => x) μ := int_on_support hk hs continuous_id
  have hi := L.integrable_comp hid
  have hsum : Integrable (fun x => f x + L x) μ := (int_on_support hk hs hf).add hi
  rw [integral_sub hsum (integrable_const b),integral_add (int_on_support hk hs hf) hi,
    L.integral_comp_comm hid,integral_const,probReal_univ,one_smul]

lemma compare_vertices (hk : IsConvexBody K) {ν : Measure (V d)} [IsProbabilityMeasure ν]
    (hs : ∀ᵐ x ∂ν, x ∈ K) (hc : (∫ x, x ∂ν) = center K) {A : Finset (V d)}
    (hν : ν.restrict (A : Set (V d))ᶜ ≤ uniformOn K)
    {f : V d → ℝ} (hf : Continuous f)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (L : V d →L[ℝ] ℝ) (b : ℝ),
      (∀ x ∈ K, 0 ≤ f x + L x - b) ∧ ∀ x ∈ A, f x + L x - b < ε) :
    (∫ x, f x ∂ν) ≤ ∫ x, f x ∂uniformOn K := by
  have := uniformOn_probability hk
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨L,b,hg,hA⟩ := h ε he
  let g := fun x => f x + L x - b
  let u := fun x => max (g x - ε) 0
  have hgc : Continuous g := (hf.add L.continuous).sub continuous_const
  have hu : Continuous u := (hgc.sub continuous_const).max continuous_const
  have hi := int_on_body hk hu
  have hv : (∫ x, u x ∂ν) ≤ ∫ x, u x ∂uniformOn K := by
    have hz : ∀ x ∉ (A : Set (V d))ᶜ, u x = 0 := by
      intro x hx
      exact max_eq_right (sub_nonpos.mpr (hA x (not_not.mp hx)).le)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := ν) hz]
    exact integral_mono_measure hν (Eventually.of_forall fun _ => le_max_right _ _) hi
  have hlow : (∫ x, g x ∂ν) ≤ (∫ x, u x ∂ν) + ε := by
    have hle := integral_mono (int_on_support hk.1 hs hgc)
      ((int_on_support hk.1 hs hu).add (integrable_const ε))
      (show g ≤ u + (fun _ => ε) from fun x => sub_le_iff_le_add.mp (le_max_left _ _))
    simpa only [Pi.add_apply,integral_add (int_on_support hk.1 hs hu) (integrable_const ε),
      integral_const,probReal_univ,one_smul] using hle
  have hupp : (∫ x, u x ∂uniformOn K) ≤ ∫ x, g x ∂uniformOn K :=
    integral_mono_ae hi (int_on_body hk hgc) ((uniformOn_ae hk.1).mono fun x hx =>
      max_le (sub_le_self _ he.le) (hg x hx))
  unfold g at hlow hupp
  rw [affine_integral hk.1 hs hf,hc] at hlow
  rw [affine_integral hk.1 (uniformOn_ae hk.1) hf] at hupp
  unfold center at hlow
  linarith

/-- Exact equivalence, for a fixed body and a fixed number of copies.
The relaxed marginal can depend on the simplex. -/
theorem free_vertices_iff (hk : IsConvexBody K) (hn : 0 < n) :
    FreeVertices n K ↔ CompletelyMixable n (uniformOn K) := by
  rw [← exact_iff K hk n]
  constructor
  · intro h
    apply scalar_exact hk hn
    intro f hf
    obtain ⟨A,hA,he⟩ := small_on_vertices hk hf
    obtain ⟨ν,hν,hdom,π,hπ,hx,hm⟩ := h A hA
    change ∀ i : Fin n, π.map (fun x => x i) = ν at hm
    let i : Fin n := ⟨0,hn⟩
    have hs : ∀ᵐ x ∂ν, x ∈ K := by
      rw [← hm i,ae_map_iff (μ := π) (f := fun x => x i) (p := fun y => y ∈ K) (measurable_pi_apply i).aemeasurable
        hk.1.measurableSet]
      exact hx.mono fun _ ht => ht.1 i
    have hi : Integrable (fun y => y) ν := int_on_support hk.1 hs continuous_id
    have hc : (∫ y, y ∂ν) = center K := by
      have heq := forced_sum hi hm (s := n • center K) (hx.mono fun _ ht => ht.2)
      rw [← Nat.cast_smul_eq_nsmul ℝ,← Nat.cast_smul_eq_nsmul ℝ] at heq
      exact (smul_right_injective (V d) (by positivity : (n:ℝ) ≠ 0) heq).symm
    have hle := compare_vertices hk hs hc hdom hf he
    have hf' (j : Fin n) : Integrable f (π.map (fun x => x j)) := by
      rw [hm]; exact int_on_support hk.1 hs hf
    have hj (j) : Integrable (fun x => f (x j)) π :=
      (hf' j).comp_measurable (measurable_pi_apply j)
    have he' (j) : (∫ x, f (x j) ∂π) = ∫ y, f y ∂ν := by
      rw [← hm j,integral_map (measurable_pi_apply j).aemeasurable hf.aestronglyMeasurable]
    obtain ⟨x,hx',hl⟩ := sample_le hx (integrable_finsetSum _ fun j _ => hj j)
    refine ⟨x,hx',hl.trans ?_⟩
    rw [integral_finsetSum _ (fun j _ => hj j)]
    simp only [he',Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  · rintro ⟨π,hπ,hm,hs⟩ A _
    refine ⟨uniformOn K,uniformOn_probability hk,Measure.restrict_le_self,π,hπ,?_,hm⟩
    have ha : ∀ᵐ x ∂π, ∀ i, x i ∈ K := by
      apply ae_all_iff.mpr
      intro i
      apply ae_of_ae_map (measurable_pi_apply i).aemeasurable
      rw [hm]
      exact uniformOn_ae hk.1
    exact ha.and hs

end Wang
