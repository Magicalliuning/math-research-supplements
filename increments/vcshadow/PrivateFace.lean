import SparseClassification

/-!
# A local independence argument on a (d+2)-face

The other rows may come from arbitrary places in the shadow, as long as
their traces on U are realized by actual members. No bound on the size
of the ground set or on the number of upper members is needed.
-/
namespace VCShadow
open Finset

variable {α : Type*} [DecidableEq α] {F H : Finset (Finset α)}
  {d : ℕ} {X Y Z U A B : Finset α}

/-- The projection of X to U occurs among the projections of F. -/
def Recorded (F : Finset (Finset α)) (U X : Finset α) : Prop :=
  ∃ A ∈ F, U ∩ A = U ∩ X

theorem Recorded.restrict (h : Recorded F U X) (hy : Y ⊆ U) :
    ∃ A ∈ F, Y ∩ A = Y ∩ X := by
  obtain ⟨A,ha,hA⟩ := h
  refine ⟨A,ha,?_⟩
  calc
    Y ∩ A = (Y ∩ U) ∩ A := by rw [inter_eq_left.mpr hy]
    _ = Y ∩ X := by rw [inter_assoc,hA,← inter_assoc,inter_eq_left.mpr hy]

theorem face_pair (hu : U.card = d+2) (hx : X ⊆ U) (hxc : X.card = d+1)
    (hy : Y ⊆ U) (hyc : Y.card = d+1) (hne : X ≠ Y) :
    (X ∩ Y).card = d ∧ X ∪ Y = U := by
  have hlt : X ⊂ X ∪ Y := by
    refine ⟨subset_union_left,fun hh => ?_⟩
    exact hne (eq_of_subset_of_card_le
      (subset_union_right.trans hh) (by omega)).symm
  have hc := card_lt_card hlt
  have he := eq_of_subset_of_card_le (union_subset hx hy) (by omega)
  have ht := card_union_add_card_inter X Y
  rw [he] at ht
  exact ⟨by omega,he⟩

/-- Unless some d-subface forces the whole of U, any two different
facets have at least one of their two directed intersections witnessed. -/
theorem face_pair_trace (hu : U.card = d+2)
    (hf : ∀ P ⊆ U, P.card = d → ∃ A ∈ F, P ⊆ A ∧ ¬ U ⊆ A)
    (hx : X ⊆ U) (hxc : X.card = d+1) (hy : Y ⊆ U) (hyc : Y.card = d+1)
    (hn : X ≠ Y) (hm : ∀ A ∈ F, X ∩ A ≠ X ∩ Y) : Recorded F U X := by
  obtain ⟨hp,hxy⟩ := face_pair hu hx hxc hy hyc hn
  obtain ⟨A,ha,hpa,hna⟩ := hf _ (inter_subset_left.trans hx) hp
  have hxr : X ⊆ A := by
    have hle := card_lt_card (show X ∩ Y ⊂ X ∩ A from
      ⟨subset_inter inter_subset_left hpa, fun hh =>
        hm _ ha (Subset.antisymm hh (subset_inter inter_subset_left hpa))⟩)
    have he := eq_of_subset_of_card_le (show X ∩ A ⊆ X from inter_subset_left) (by omega)
    exact inter_eq_left.mp he
  have hlt := card_lt_card (show U ∩ A ⊂ U from
    ⟨inter_subset_left,fun hh => hna (hh.trans inter_subset_right)⟩)
  refine ⟨A,ha,?_⟩
  rw [inter_eq_right.mpr hx]
  exact (eq_of_subset_of_card_le (subset_inter hx hxr) (by omega)).symm

variable [Fintype α]

theorem Active.excludes_face (h : Active d H) (hr : ∀ R ∈ H, R.card = d+1)
    (hv : F.vcDim ≤ d) (hu : U.card = d+2) (hub : U ⊆ B) (hb : B ∈ F)
    (hf : ∀ P ⊆ U, P.card = d → ∃ A ∈ F, P ⊆ A ∧ ¬ U ⊆ A)
    (he : ∀ R ∈ H, R ⊆ U ∨ Recorded F U R)
    (hx : X ∈ H) (hxu : X ⊆ U) : False := by
  have hall (R : Finset α) (hR : R ∈ H) : Recorded F U R := by
    rcases he R hR with hrU | hrec
    · obtain ⟨P,hp⟩ := exists_missing hv (hr R hR)
      obtain ⟨S,hS,hRS⟩ := h.all_traces hr hR hp.sub
      have hmiss (A : Finset α) (ha : A ∈ F) : R ∩ A ≠ R ∩ S :=
        fun hA => hp.absent A ha (hA.trans hRS)
      rcases he S hS with hsU | hrec
      · have hne : R ≠ S := by
          rintro rfl
          exact hmiss B hb ((inter_eq_left.mpr (hrU.trans hub)).trans (inter_self _).symm)
        exact face_pair_trace hu hf hrU (hr R hR) hsU (hr S hS) hne hmiss
      · obtain ⟨A,ha,hA⟩ := hrec.restrict hrU
        exact (hmiss A ha hA).elim
    · exact hrec
  have hsh : F.Shatters X := by
    intro P hp
    obtain ⟨R,hr',heq⟩ := h.all_traces hr hx hp
    obtain ⟨A,ha,hA⟩ := (hall R hr').restrict hxu
    exact ⟨A,ha,hA.trans heq⟩
  have := hsh.card_le_vcDim.trans hv
  rw [hr _ hx] at this
  omega

/-- Adjoining every facet of U preserves independence on a uniform
background with realized projections. -/
theorem adjoin_facets (hv : F.vcDim ≤ d) (hu : U.card = d+2)
    (hub : U ⊆ B) (hb : B ∈ F)
    (hf : ∀ P ⊆ U, P.card = d → ∃ A ∈ F, P ⊆ A ∧ ¬ U ⊆ A)
    (hr : ∀ R ∈ H, R.card = d+1) (he : ∀ R ∈ H, Recorded F U R)
    (hi : Function.Injective (incidence d H)) :
    Function.Injective (incidence d (H ∪ U.powersetCard (d+1))) := by
  by_contra hn
  obtain ⟨G,hg,h⟩ := active_subset hn
  have hgr (R : Finset α) (hR : R ∈ G) : R.card = d+1 :=
    (mem_union.mp (hg hR)).elim (hr R) fun hh => (mem_powersetCard.mp hh).2
  have hge (R : Finset α) (hR : R ∈ G) : R ⊆ U ∨ Recorded F U R :=
    (mem_union.mp (hg hR)).elim (fun hh => Or.inr (he R hh))
      fun hh => Or.inl (mem_powersetCard.mp hh).1
  have hs : G ⊆ H := by
    intro R hR
    exact (mem_union.mp (hg hR)).resolve_right fun hh =>
      h.excludes_face hgr hv hu hub hb hf hge hR (mem_powersetCard.mp hh).1
  obtain ⟨⟨X,hX⟩,μ,hμ,hz⟩ := h
  let ρ : H → ℚ := fun A => if ha : A.val ∈ G then μ ⟨A.val,ha⟩ else 0
  have hzero : incidence d H ρ = 0 := by
    funext S
    let g (A : Finset α) := if S.val ⊆ A then (if ha : A ∈ G then μ ⟨A,ha⟩ else 0) else 0
    change (∑ A : H, g A.val) = (0 : ℚ)
    rw [sum_coe_sort H g, ← sum_subset hs (f := g) (by
      intro A _ hn'
      simp [g,hn']), ← sum_coe_sort G g]
    refine Eq.trans ?_ (exact_moments_zero hz S.val (mem_shadow.mp S.property).1)
    exact sum_congr rfl fun A _ => by simp only [g,dif_pos A.property]
  have hx := congrFun (hi (hzero.trans (map_zero _).symm)) ⟨X,hs hX⟩
  exact hμ ⟨X,hX⟩ (by simpa [ρ,hX] using hx)

end VCShadow
#print axioms VCShadow.adjoin_facets
