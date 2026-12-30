import ShieldedTraces

/-!
# Relaying ranks across a shared face using two ordinary points per member

Write ordinary for points outside Z. Even two points that never occur
together can have common shadow exchanges. These provide the links
between ranks when a shared face has few ordinary points.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {Z A B T : Finset α} {k : ℕ} {x y z : α}

structure PairRelay (k : ℕ) (F : Finset (Finset α)) (Z : Finset α) : Prop where
  two : 2 ≤ k
  ac : IsAC F
  large : Large (k+1) F
  prot : Protected (k+1) F Z
  swap : ∀ x ∉ Z, ∀ y ∉ Z, (twins x y (shadow (k+1) F)).Nonempty →
    Layer k (twins x y F) ∧ shadow k (twins x y F) = twins x y (shadow (k+1) F)

theorem PairRelay.joint (h : PairRelay k F Z) (hx : x ∉ Z) (hy : y ∉ Z)
    (he : y ∈ nbr x F) : ∃ r, ∀ A ∈ F, x ∈ A → y ∈ A → A.card = r := by
  have hk := h.two
  obtain ⟨hyx,C,hc,hxc,hyc⟩ := mem_nbr.mp he
  obtain ⟨w,hw⟩ := sdiff_nonempty.mpr (show ¬ C ⊆ {x,y} from fun hs => by
    have := (h.large _ hc).trans ((card_le_card hs).trans card_le_two)
    omega)
  obtain ⟨hwc,hwn⟩ := mem_sdiff.mp hw
  simp only [mem_insert,mem_singleton,not_or] at hwn
  obtain ⟨T,ht,_⟩ := mem_used.mp (shadow_twins_support (by omega : 1 ≤ k) h.large
    hyx.symm hc hxc hyc hwc hwn.1 hwn.2)
  obtain ⟨hlay,hf⟩ := h.swap x hx y hy ⟨T,ht⟩
  have hs : ExactSwap k F x y := ⟨he,hlay,hf⟩
  obtain ⟨s,Q,hr,hq,hD⟩ := hlay
  refine ⟨s+1,?_⟩
  intro A ha hxa hya
  have hle := exchange_rank hs (by omega) h.ac h.large ha hxa hya hD
  let V := (A.erase x).erase y
  have hsub : V ⊆ Q := by
    intro i hi
    obtain ⟨hiy,hi'⟩ := mem_erase.mp hi
    obtain ⟨hix,hia⟩ := mem_erase.mp hi'
    have hh := hs.in_support (by omega) h.large (in_pair.mpr ⟨A,ha,hxa,hya,hia⟩) hix hiy
    rw [hD,layer_points hr hq] at hh
    exact hh
  have hv : V.card ≤ s := (card_le_card
    (show V ⊆ A.erase x from erase_subset _ _)).trans (by rw [card_erase_of_mem hxa];omega)
  obtain ⟨U,hvu,hu,hcu⟩ := exists_subsuperset_card_eq hsub hv (by omega)
  have htwin : U ∈ twins x y F := hD.symm.subset (mem_powersetCard.mpr ⟨hu,hcu⟩)
  obtain ⟨hxU,_,hU,_⟩ := twins_lift h.ac htwin
  have hsmall : A \ insert x U ⊆ {y} := by
    intro i hi
    obtain ⟨hia,hn⟩ := mem_sdiff.mp hi
    apply mem_singleton.mpr
    by_contra hiy
    have hix : i ≠ x := fun hh => hn (mem_insert.mpr (Or.inl hh))
    exact hn (mem_insert_of_mem (hvu (mem_erase.mpr ⟨hiy,mem_erase.mpr ⟨hix,hia⟩⟩)))
  refine le_antisymm hle (le_of_not_gt ?_)
  intro hlt
  obtain ⟨i,hi,hiz⟩ := h.prot.hit _ ha _ hU (by rw [card_insert_of_notMem hxU,hcu];exact hlt)
    ((card_le_card hsmall).trans_lt (by rw [card_singleton];omega))
  exact hy ((mem_singleton.mp (hsmall hi)) ▸ hiz)

theorem PairRelay.same (h : PairRelay k F Z) (ha : A ∈ F) (hb : B ∈ F)
    (hx : x ∉ Z) (hy : y ∉ Z) (hn : x ≠ y) (hxa : x ∈ A) (hya : y ∈ A)
    (hxb : x ∈ B) (hyb : y ∈ B) : A.card = B.card := by
  obtain ⟨_,hh⟩ := h.joint hx hy (mem_nbr.mpr ⟨hn.symm,A,ha,hxa,hya⟩)
  exact (hh _ ha hxa hya).trans (hh _ hb hxb hyb).symm

theorem PairRelay.lifts (h : PairRelay k F Z) (ha : A ∈ F) (hb : B ∈ F)
    (hx : x ∉ Z) (hy : y ∉ Z) (hn : x ≠ y) (hxa : x ∈ A) (hyb : y ∈ B)
    (hs : T ⊆ A ∩ B) (hc : T.card = k) (hxt : x ∉ T) (hyt : y ∉ T) :
    ∃ U, T ⊆ U ∧ x ∉ U ∧ y ∉ U ∧ insert x U ∈ F ∧ insert y U ∈ F := by
  have hmem : T ∈ twins x y (shadow (k+1) F) := (twins_iff (shadow_ac _ _)).mpr
    ⟨hxt,hyt,mem_shadow.mpr ⟨by rw [card_insert_of_notMem hxt,hc],A,ha,
      insert_subset_iff.mpr ⟨hxa,hs.trans inter_subset_left⟩⟩,
      mem_shadow.mpr ⟨by rw [card_insert_of_notMem hyt,hc],B,hb,
        insert_subset_iff.mpr ⟨hyb,hs.trans inter_subset_right⟩⟩,hn⟩
  rw [← (h.swap x hx y hy ⟨T,hmem⟩).2] at hmem
  obtain ⟨_,U,hu,htu⟩ := mem_shadow.mp hmem
  exact ⟨U,htu,twins_lift h.ac hu⟩

theorem PairRelay.second (h : PairRelay k F Z) (ha : A ∈ F) (x : α) :
    ∃ u ∈ A, u ∉ Z ∧ u ≠ x := by
  have hk := h.two
  have := h.prot.outside A ha
  obtain ⟨u,hu⟩ := sdiff_nonempty.mpr (show ¬ A \ Z ⊆ {x} from fun hs =>
    by have := card_le_card hs;rw [card_singleton] at this;omega)
  exact ⟨u,(mem_sdiff.mp (mem_sdiff.mp hu).1).1,(mem_sdiff.mp (mem_sdiff.mp hu).1).2,
    fun he => (mem_sdiff.mp hu).2 (mem_singleton.mpr he)⟩

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.PairRelay.joint
#print axioms VCShadow.FieldProof.PairRelay.lifts
