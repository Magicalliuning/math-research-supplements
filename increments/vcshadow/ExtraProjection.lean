import FreeSupport

/-! Adding one more projected row to the independent facets. -/
namespace VCShadow
open Finset
variable {α : Type*} [DecidableEq α] {d : ℕ}
  {F G H : Finset (Finset α)} {X Y U B C : Finset α}

theorem Active.contradicts (h : Active d G) (hs : G ⊆ H)
    (hi : Function.Injective (incidence d H)) : False := by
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

variable [Fintype α]

theorem adjoin_one (hv : F.vcDim ≤ d) (hxc : X.card = d+1) (hx : X ⊆ B) (hb : B ∈ F)
    (hr : ∀ R ∈ H, R.card = d+1) (he : ∀ R ∈ H, Recorded F X R)
    (hi : Function.Injective (incidence d H)) :
    Function.Injective (incidence d (insert X H)) := by
  by_contra hn
  obtain ⟨G,hg,h⟩ := active_subset hn
  have hgr (R : Finset α) (hR : R ∈ G) : R.card = d+1 := by
    rcases mem_insert.mp (hg hR) with rfl | h'
    · exact hxc
    · exact hr _ h'
  have hnx : X ∉ G := by
    intro hX
    have hsh : F.Shatters X := by
      intro P hp
      obtain ⟨R,hR,rfl⟩ := h.all_traces hgr hX hp
      rcases mem_insert.mp (hg hR) with rfl | h'
      · exact ⟨B,hb,(inter_eq_left.mpr hx).trans (inter_self _).symm⟩
      · exact he R h'
    have := hsh.card_le_vcDim.trans hv
    omega
  exact h.contradicts (fun R hr' => (mem_insert.mp (hg hr')).resolve_left
    (fun he' => hnx (he' ▸ hr'))) hi

theorem Tight.extra_projection (ht : Tight d F) (hd : 1 ≤ d) (hac : IsAC F)
    (hv : F.vcDim ≤ d) (hl : Large d F) (hb : B ∈ F)
    (hu : U ⊆ B) (hc : U.card = d+2) (hp : ∀ A ∈ F, U ⊆ A → A = B)
    (hC : C ∈ larger d F) (hx : X ⊆ C) (hxc : X.card = d+1)
    (hn : ¬ X ⊆ U) (he : Recorded F U X) :
    d+3 ≤ (larger d F).card := by
  let H := bottom d F
  have hs : H ⊆ F := filter_subset _ _
  obtain ⟨hcf,hcb⟩ := mem_filter.mp hC
  have hxH : X ∉ H := by
    intro h
    rw [hac _ (hs h) _ hcf hx] at hxc
    omega
  have h1 := adjoin_one hv hxc hx hcf (H := H)
    (fun _ h => (mem_filter.mp h).2) (fun R hR => ⟨R,hs hR,rfl⟩) (bottom_independent hac hv)
  have hi := adjoin_facets hv hc hu hb (ht.free_face hd hl hb hu hp)
    (H := insert X H) (by
      intro R hr
      rcases mem_insert.mp hr with rfl | hr'
      · exact hxc
      · exact (mem_filter.mp hr').2)
    (by
      intro R hr
      rcases mem_insert.mp hr with rfl | hr'
      · exact he
      · exact ⟨R,hs hr',rfl⟩) h1
  have hdis : Disjoint (insert X H) (U.powersetCard (d+1)) := by
    refine disjoint_left.mpr ?_
    intro R hr hr'
    rcases mem_insert.mp hr with rfl | hm
    · exact hn (mem_powersetCard.mp hr').1
    have heq := hac R (hs hm) B hb ((mem_powersetCard.mp hr').1.trans hu)
    have hrC := (mem_powersetCard.mp hr').2
    have := card_le_card hu
    rw [heq] at hrC
    omega
  have hsub : shadow d (insert X H ∪ U.powersetCard (d+1)) ⊆ shadow d F := by
    intro T hT
    obtain ⟨htc,R,hr,htr⟩ := mem_shadow.mp hT
    rcases mem_union.mp hr with h | h
    · rcases mem_insert.mp h with rfl | h'
      · exact mem_shadow.mpr ⟨htc,C,hcf,htr.trans hx⟩
      · exact mem_shadow.mpr ⟨htc,R,hs h',htr⟩
    · exact mem_shadow.mpr ⟨htc,B,hb,htr.trans ((mem_powersetCard.mp h).1.trans hu)⟩
  have hle := (card_le_shadow_of_injective hi).trans (card_le_card hsub)
  rw [card_union_of_disjoint hdis,card_insert_of_notMem hxH,facets_size hc,
    ← ht.equal,← split_count hl] at hle
  unfold H at hle
  omega

theorem Tight.small_intersection (ht : Tight d F) (hd : 1 ≤ d) (hac : IsAC F)
    (hv : F.vcDim ≤ d) (hl : Large d F) (hb : B ∈ F)
    (hu : U ⊆ B) (hc : U.card = d+2) (hp : ∀ A ∈ F, U ⊆ A → A = B)
    (hC : C ∈ larger d F) (hint : (U ∩ C).card ≤ d) :
    d+3 ≤ (larger d F).card := by
  have hcb := (mem_filter.mp hC).2
  obtain ⟨X,hix,hx,hxc⟩ := exists_subsuperset_card_eq
    (show U ∩ C ⊆ C from inter_subset_right) (by omega : (U ∩ C).card ≤ d+1) hcb.le
  have hn : ¬ X ⊆ U := by
    intro h
    have := card_le_card (subset_inter h hx)
    omega
  exact ht.extra_projection hd hac hv hl hb hu hc hp hC hx hxc hn
    ⟨C,(mem_filter.mp hC).1,Subset.antisymm (subset_inter inter_subset_left hix)
      (inter_subset_inter Subset.rfl hx)⟩

end VCShadow
#print axioms VCShadow.Tight.extra_projection
