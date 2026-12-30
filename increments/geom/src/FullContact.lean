import OpenSimplex
import ThreeCopies

noncomputable section
open MeasureTheory Set Filter Topology
open OMA.S_finance_convex_body_complete_mixability
namespace Wang

variable {d k n : ℕ} {K : Set (V d)} {A : Finset (V d)} {g : V d → ℝ}

lemma center_interior (hk : IsConvexBody K) : center K ∈ interior K := by
  have := uniformOn_probability hk
  by_contra hout
  obtain ⟨L,hL⟩ := geometric_hahn_banach_open_point hk.2.1.interior isOpen_interior hout
  have hs : K ⊆ {x | L x ≤ L (center K)} := by
    have he : closure (interior K) ⊆ {x | L x ≤ L (center K)} :=
      closure_minimal (fun x hx => (hL x hx).le) (isClosed_le L.continuous continuous_const)
    rwa [hk.2.1.closure_interior_eq_closure_of_nonempty_interior hk.2.2,
      hk.1.isClosed.closure_eq] at he
  have hi := L.integrable_comp (id_int hk)
  let f := fun x => L (center K) - L x
  have hf : 0 ≤ᵐ[uniformOn K] f :=
    (uniformOn_ae hk.1).mono fun _ hx => sub_nonneg.mpr (hs hx)
  have hz : (∫ x, f x ∂uniformOn K) = 0 := by
    unfold f
    rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul,
      L.integral_comp_comm (id_int hk)]
    exact sub_self _
  have he := (integral_eq_zero_iff_of_nonneg_ae hf ((integrable_const _).sub hi)).mp hz
  have hh : K ⊆ {x | f x = 0} :=
    support_subset hk (isClosed_eq (continuous_const.sub L.continuous) continuous_const) he
  obtain ⟨x,hx⟩ := hk.2.2
  exact (sub_pos.mpr (hL x hx)).ne' (hh (interior_subset hx))

theorem interior_contacts (hk : IsConvexBody K) (ha : ContactSet K A)
    {U : Set (V d)} (hu : IsOpen U) (hs : (A : Set (V d)) ⊆ U) :
    center K ∈ convexHull ℝ (U ∩ interior K) := by
  let c := center K
  let F (t : ℝ) := AffineMap.homothety c t
  have hev : ∀ᶠ t in 𝓝 (1:ℝ), ∀ a ∈ (A : Set (V d)), F t a ∈ U := by
    apply (eventually_all_finite A.finite_toSet).mpr
    intro a haa
    have h : Continuous (fun t => F t a) := by
      simp only [F,AffineMap.homothety_apply,vsub_eq_sub,vadd_eq_add]
      fun_prop
    exact h.continuousAt.preimage_mem_nhds
      (hu.mem_nhds (by simp [F,hs haa]))
  have hlt : ∀ᶠ t in 𝓝[<] (1:ℝ), t < 1 := self_mem_nhdsWithin
  have hgt : ∀ᶠ t in 𝓝 (1:ℝ), 0 < t := isOpen_Ioi.mem_nhds (by simp : (1:ℝ) ∈ Ioi 0)
  obtain ⟨t,⟨ht,ht'⟩,ht1⟩ := (((hev.and hgt).filter_mono nhdsWithin_le_nhds).and hlt).exists
  have hm : F t '' (A : Set (V d)) ⊆ U ∩ interior K := by
    rintro _ ⟨a,haa,rfl⟩
    refine ⟨ht a haa,?_⟩
    rw [show F t = AffineMap.homothety c t from rfl,AffineMap.homothety_eq_lineMap,
      AffineMap.lineMap_apply_module]
    exact hk.2.1.combo_interior_self_mem_interior (center_interior hk)
      (ha.inside haa) (sub_pos.mpr ht1) ht'.le (sub_add_cancel _ _)
  apply convexHull_mono hm
  rw [← (F t).image_convexHull]
  exact ⟨c,ha.span,by simp [F,c]⟩

structure InteriorSimplex (K : Set (V d)) (A : Finset (V d)) : Prop where
  contact : ContactSet K A
  inside : (A : Set (V d)) ⊆ interior K
  full : A.card = d+1
  strict : center K ∈ interior (convexHull ℝ (A : Set (V d)))

theorem Gap.full (h : Gap n K A g) (hk : IsConvexBody K) :
    ∃ B, InteriorSimplex K B ∧ Gap n K B g := by
  let U := interior {x | g x = 0}
  have hu : (A : Set (V d)) ⊆ U := fun _ ha => mem_interior_iff_mem_nhds.mpr (h.vanish _ ha)
  have hc := interior_contacts hk h.contact isOpen_interior hu
  obtain ⟨B,hB,hcB,hi,hcard⟩ := open_simplex (isOpen_interior.inter isOpen_interior) hc
  have hsub : (B : Set (V d)) ⊆ interior K := hB.trans inter_subset_right
  have ht : ContactSet K B := ⟨hsub.trans interior_subset,interior_subset hcB,hi,hcard.le⟩
  exact ⟨B,⟨ht,hsub,hcard,hcB⟩,ht,h.cont,h.nn,
    fun _ hb => mem_interior_iff_mem_nhds.mp (hB hb).1,h.strict⟩

def InteriorResidual (k : ℕ) (K : Set (V d)) : Prop :=
  ∀ A, InteriorSimplex K A → Scarce k K A →
    ∃ ν : Measure (V d), IsProbabilityMeasure ν ∧
      ν.restrict (A : Set (V d))ᶜ ≤ uniformOn K ∧
      Joint (fixedSum (k+2) K ((k+2) • center K)) (fun _ => ν)

theorem interior_residual_iff (hk : IsConvexBody K) :
    InteriorResidual k K ↔ CompletelyMixable (k+2) (uniformOn K) := by
  constructor
  · intro hr
    by_contra hf
    obtain ⟨_,_,h⟩ := gap_of_failure hk (by omega) hf
    obtain ⟨A,hA,hg⟩ := h.full hk
    obtain ⟨ν,hν,hdom,hj⟩ := hr A hA (hg.scarce hk)
    exact hg.no_relaxed hk hdom hj
  · exact fun hm A hA _ => (free_vertices_iff hk (by omega)).mpr hm A hA.contact

theorem interior_reduction :
    WangProblem ↔ ∀ (d : ℕ) (K : Set (V d)), 2 ≤ d → IsConvexBody K → InteriorResidual (d-1) K := by
  rw [reduction]
  exact ⟨fun h d K hd hk => (interior_residual_iff hk).mpr ((residual_iff hk).mp (h d K hd hk)),
    fun h d K hd hk => (residual_iff hk).mpr ((interior_residual_iff hk).mp (h d K hd hk))⟩

/-- This is the individual reflection test in R2, without any packing
constraint. The prefix may have repeated entries. -/
def SmallPairs (k : ℕ) (K : Set (V d)) (A : Finset (V d)) : Prop :=
  ∀ p : Fin k → V d, (∀ i, p i ∈ A) →
    ((k+2:ℕ):ℝ) * volume.real (lens K (remainder K p)) < 2 * volume.real K

theorem Scarce.small_pairs (h : Scarce k K A) (hc : ContactSet K A) : SmallPairs k K A := by
  obtain ⟨U,B,_,hu,hlt,_,hs⟩ := h
  intro p hp
  have hpack : Packed K (fun _ : Fin 1 => lens K (remainder K p)) (fun _ => 1) := by
    refine ⟨fun _ => zero_le_one,Eventually.of_forall fun x => ?_⟩
    rw [Fin.sum_univ_one]
    classical
    simp only [indicator_apply]
    split <;> norm_num
  have hh := hs 1 (fun _ => p) (fun _ => 1) (fun _ i => ⟨hc.inside (hp i),hu (hp i)⟩) hpack
  rw [Fin.sum_univ_one,one_mul] at hh
  exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans_lt hlt

/-- The full-dimensional step alone suffices. Even in that step all the
vertices may be required to lie strictly inside K and the centroid strictly
inside their convex hull. -/
theorem full_only (hk : IsConvexBody K) :
    CompletelyMixable (k+2) (uniformOn K) ↔
    ∀ A, InteriorSimplex K A → SmallPairs k K A →
      ∃ ν : Measure (V d), IsProbabilityMeasure ν ∧ ν.restrict (A : Set (V d))ᶜ ≤ uniformOn K ∧
        Joint (fixedSum (k+2) K ((k+2) • center K)) (fun _ => ν) := by
  constructor
  · exact fun hm A hA _ => (free_vertices_iff hk (by omega)).mpr hm A hA.contact
  · intro h
    exact (interior_residual_iff hk).mp fun A hA hscarce =>
      h A hA (hscarce.small_pairs hA.contact)

end Wang
