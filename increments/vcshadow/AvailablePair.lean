import LocalFrame

/-!
# Pairs with at least two exchanges in the shadow

The endpoints need not co-occur. Their exchange support contains
every point lying in at least two of the shadow exchange faces.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] [Fintype α]
    {F : Finset (Finset α)} {Z A B Q T : Finset α} {k : ℕ} {x y z w : α}

structure Available (k : ℕ) (F : Finset (Finset α)) (Z : Finset α) (x y : α) : Prop where
  left : x ∉ Z
  right : y ∉ Z
  count : 2 ≤ (twins x y (shadow (k+1) F)).card

omit [Fintype α] in
theorem Available.symm (p : Available k F Z x y) : Available k F Z y x := by
  refine ⟨p.right,p.left,?_⟩
  rw [exchange_symm (shadow_ac _ _) y x]
  exact p.count

omit [Fintype α] in
theorem Available.ne (p : Available k F Z x y) : x ≠ y := by
  have h := p.count
  obtain ⟨U,hu⟩ := card_pos.mp (show 0 < (twins x y (shadow (k+1) F)).card by omega)
  exact ((twins_iff (shadow_ac _ _)).mp hu).2.2.2.2

omit [Fintype α] in
theorem LocalFrame.available (h : LocalFrame k F Z) (hx : x ∉ Z) (hy : y ∉ Z)
    (he : y ∈ nbr x F) : Available k F Z x y :=
  ⟨hx,hy,h.two_swaps he⟩

omit [Fintype α] in
theorem LocalFrame.near (h : LocalFrame k F Z) (p : Available k F Z x y) :
    NearComplete k (twins x y F) := by
  have h1 := h.swaps x p.left y p.right
  have h2 := p.count
  have h3 := card_le_card (shadow_twins (k := k) h.ac x y)
  exact h.prev _ Z (card_pos.mp (by omega)) (twins_ac h.ac x y)
    (double_vc (project_vc h.vc x) y) (twins_rank h.ac h.large x y)
    (h.sep.exchange h.ac x y) (by omega)

theorem LocalFrame.compare (h : LocalFrame k F Z) (p : Available k F Z x y) :
    (twins x y F).card ≤ (shadow k (twins x y F)).card ∧
    ((twins x y F).card = (shadow k (twins x y F)).card ↔ Layer k (twins x y F)) := by
  have h1 := h.swaps x p.left y p.right
  have h2 := p.count
  have hk := h.two
  have hh := h.sep.exchange h.ac x y
  exact protected_shadow (by omega) (card_pos.mp (by omega)) (twins_ac h.ac x y)
    (double_vc (project_vc h.vc x) y) (twins_rank h.ac h.large x y) hh.outside hh.hit

theorem LocalFrame.spare (h : LocalFrame k F Z) (p : Available k F Z x y) :
    (twins x y (shadow (k+1) F) \ shadow k (twins x y F)).card ≤ 1 := by
  have := h.swaps x p.left y p.right
  have := (h.compare p).1
  have := card_sdiff_add_card_eq_card (shadow_twins (k := k) h.ac x y)
  omega

theorem LocalFrame.shared_point (h : LocalFrame k F Z) (p : Available k F Z x y)
    (ha : A ∈ twins x y (shadow (k+1) F)) (hb : B ∈ twins x y (shadow (k+1) F))
    (hne : A ≠ B) (hza : z ∈ A) (hzb : z ∈ B) : z ∈ usedPoints (twins x y F) := by
  by_contra hn
  have hh (S : Finset α) (hs : S ∈ twins x y (shadow (k+1) F)) (hz : z ∈ S) :
      S ∈ twins x y (shadow (k+1) F) \ shadow k (twins x y F) := by
    refine mem_sdiff.mpr ⟨hs,?_⟩
    intro he
    obtain ⟨_,U,hu,hU⟩ := mem_shadow.mp he
    exact hn (in_used hu (hU hz))
  exact hne (card_le_one.mp (h.spare p) A (hh A ha hza) B (hh B hb hzb))

omit [Fintype α] in
theorem LocalFrame.cover (h : LocalFrame k F Z) (p : Available k F Z x y)
    (ht : T ⊆ usedPoints (twins x y F)) (hc : T.card ≤ k) :
    ∃ U ∈ twins x y F, T ⊆ U := by
  have hk := h.two
  obtain ⟨s,hs,_,_,hfill⟩ := (h.near p).fills (by omega)
  obtain ⟨U,hu,_,hT⟩ := hfill T ht (by omega)
  exact ⟨U,hu,hT⟩

omit [Fintype α] in
theorem LocalFrame.paired (h : LocalFrame k F Z) (p : Available k F Z x y)
    (hz : z ∈ usedPoints (twins x y F)) (hw : w ∈ usedPoints (twins x y F)) :
    ∃ A ∈ F, x ∈ A ∧ z ∈ A ∧ w ∈ A := by
  obtain ⟨U,hu,hU⟩ := h.cover p (insert_subset_iff.mpr
    ⟨hz,singleton_subset_iff.mpr hw⟩) (card_le_two.trans h.two)
  exact ⟨_,(twins_lift h.ac hu).2.2.1,mem_insert_self _ _,
    mem_insert_of_mem (hU (mem_insert_self _ _)),
    mem_insert_of_mem (hU (mem_insert_of_mem (mem_singleton_self _)))⟩

omit [Fintype α] in
theorem LocalFrame.ends_out (h : LocalFrame k F Z) (x y : α) :
    x ∉ usedPoints (twins x y F) ∧ y ∉ usedPoints (twins x y F) := by
  constructor
  · intro hh
    obtain ⟨U,hu,hx⟩ := mem_used.mp hh
    exact (twins_lift h.ac hu).1 hx
  intro hh
  obtain ⟨U,hu,hy⟩ := mem_used.mp hh
  exact (twins_lift h.ac hu).2.1 hy

omit [Fintype α] in
theorem LocalFrame.ordinary (h : LocalFrame k F Z) (p : Available k F Z x y) :
    k ≤ (usedPoints (twins x y F) \ Z).card := by
  let W := usedPoints (twins x y F)
  have hk := h.two
  obtain ⟨s,hs,hq,_,_⟩ := (h.near p).fills (by omega)
  change W.card = s+k at hq
  by_contra! hlt
  change (W \ Z).card < k at hlt
  have hc := card_sdiff_add_card_inter W Z
  obtain ⟨U,huW,huZ⟩ := exists_subset_card_eq (show s+1 ≤ (W ∩ Z).card by omega)
  have hn := (h.near p)
  obtain ⟨t,_,hW,_,hgap⟩ := hn
  change W.card = t+k at hW
  have he : t = s := by omega
  subst t
  have hex : U.powersetCard s ⊆ W.powersetCard s := fun V hv =>
    mem_powersetCard.mpr ⟨(mem_powersetCard.mp hv).1.trans (huW.trans inter_subset_left),
      (mem_powersetCard.mp hv).2⟩
  have hsize := card_le_card (show U.powersetCard s ⊆ W.powersetCard s \ twins x y F from by
    intro V hv
    refine mem_sdiff.mpr ⟨hex hv,?_⟩
    intro hh
    have hVZ := (mem_powersetCard.mp hv).1.trans (huW.trans inter_subset_right)
    have hx := h.sep.outside _ (twins_lift h.ac hh).2.2.1
    have ho : insert x V \ Z ⊆ {x} := fun _ hi => mem_singleton.mpr
      ((mem_insert.mp (mem_sdiff.mp hi).1).resolve_right (fun h' => (mem_sdiff.mp hi).2 (hVZ h')))
    have := card_le_card ho
    rw [card_singleton] at this
    omega)
  rw [card_powersetCard,huZ] at hsize
  have hch := Nat.choose_symm (show 1 ≤ s+1 by omega)
  rw [show s+1-1 = s by omega,Nat.choose_one_right] at hch
  change (W.powersetCard s \ twins x y F).card ≤ 1 at hgap
  omega

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.LocalFrame.ordinary
