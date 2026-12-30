import ProjectionWitness

/-!
# Dimension three with a complete link at a single point

Every triple of support points through x occurs in the shadow. The
hypothesis does not require any of the triples avoiding x to occur.
-/
namespace VCShadow.Sections
open Finset

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {x y : α} {Q S : Finset α}

def TripleHub (F : Finset (Finset α)) (Q : Finset α) (x : α) : Prop :=
  x ∈ Q ∧ (∀ A ∈ F, A ⊆ Q) ∧
    ∀ S ⊆ Q, S.card = 3 → x ∈ S → S ∈ shadow 3 F

theorem TripleHub.realize (h : TripleHub F Q x) (hy : y ∈ Q) (hn : y ≠ x)
    {z : α} (hz : z ∈ Q) (hzx : z ≠ x) (hzy : z ≠ y) :
    ∃ A ∈ F, x ∈ A ∧ y ∈ A ∧ z ∈ A := by
  have he : x ∉ ({y,z} : Finset α) := by simp [hn.symm,hzx.symm]
  have hc : ({x,y,z} : Finset α).card = 3 := by
    rw [card_insert_of_notMem he,card_pair hzy.symm]
  have hs : ({x,y,z} : Finset α) ⊆ Q :=
    insert_subset_iff.mpr ⟨h.1,insert_subset_iff.mpr ⟨hy,singleton_subset_iff.mpr hz⟩⟩
  obtain ⟨_,A,ha,hA⟩ := mem_shadow.mp (h.2.2 _ hs hc (mem_insert_self _ _))
  simpa only [insert_subset_iff,singleton_subset_iff] using
    (show ∃ B ∈ F, ({x,y,z} : Finset α) ⊆ B from ⟨A,ha,hA⟩)

theorem TripleHub.paid (h : TripleHub F Q x) (hv : F.vcDim ≤ 3)
    (hy : y ∈ Q) (hn : y ≠ x) : TracesPaid 3 F x y := by
  intro T hsh hne
  obtain ⟨A,ha,hta⟩ := hsh.exists_superset
  obtain ⟨B,hb,rfl⟩ := in_cut.mp ha
  have htx : x ∉ T := fun hh => notMem_erase x B (mem_erase.mp (hta hh)).2
  have hty : y ∉ T := fun hh => notMem_erase y _ (hta hh)
  have htq : T ⊆ Q := hta.trans (((erase_subset _ _).trans (erase_subset _ _)).trans
    (h.2.1 _ hb))
  have hle := hsh.card_le_vcDim.trans (project_vc (project_vc hv x) y)
  have hp := card_pos.mpr hne
  rcases (show T.card = 1 ∨ T.card = 2 ∨ T.card = 3 by omega) with hc | hc | hc
  · have hxn : x ∉ insert y T := by simp [hn.symm,htx]
    have hq := insert_subset_iff.mpr ⟨h.1,insert_subset_iff.mpr ⟨hy,htq⟩⟩
    have h3 : (insert x (insert y T)).card = 3 := by
      rw [card_insert_of_notMem hxn,card_insert_of_notMem hty,hc]
    exact in_cut.mpr ⟨_,h.2.2 _ hq h3 (mem_insert_self _ _),by
      rw [erase_insert hxn,erase_insert hty]⟩
  · have hq := insert_subset_iff.mpr ⟨h.1,htq⟩
    have h3 : (insert x T).card = 3 := by rw [card_insert_of_notMem htx,hc]
    exact in_cut.mpr ⟨_,h.2.2 _ hq h3 (mem_insert_self _ _),by
      rw [erase_insert htx,erase_eq_self.mpr hty]⟩
  · exact projected_face (mem_shadow.mpr ⟨hc,hsh.exists_superset⟩)

theorem TripleHub.link_subset (h : TripleHub F Q x) (hl : Large 3 F)
    (hy : y ∈ Q) (hn : y ≠ x) :
    (Q.erase x).erase y ⊆ usedPoints (twins x y (shadow 3 F)) := by
  intro z hz
  obtain ⟨hzy,hx⟩ := mem_erase.mp hz
  obtain ⟨hzx,hzq⟩ := mem_erase.mp hx
  obtain ⟨A,ha,hxa,hya,hza⟩ := h.realize hy hn hzq hzx hzy
  exact shadow_twins_support (by decide : 1 ≤ 2) hl hn.symm ha hxa hya hza hzx hzy

theorem TripleHub.many (h : TripleHub F Q x) (hl : Large 3 F) (hq : 5 ≤ Q.card)
    (hy : y ∈ Q) (hn : y ≠ x) : 2 ≤ (twins x y (shadow 3 F)).card := by
  have hs := h.link_subset hl hy hn
  have hc : 3 ≤ ((Q.erase x).erase y).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hn,hy⟩),card_erase_of_mem h.1]
    omega
  by_contra! hlt
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((Q.erase x).erase y).card by omega)
  obtain ⟨T,ht,_⟩ := mem_used.mp (hs hz)
  have hsub : (Q.erase x).erase y ⊆ T := by
    intro i hi
    obtain ⟨U,hu,hiu⟩ := mem_used.mp (hs hi)
    have he := card_le_one.mp (show (twins x y (shadow 3 F)).card ≤ 1 by omega) _ hu _ ht
    exact he ▸ hiu
  obtain ⟨hxt,_,hmem,_⟩ := twins_lift (shadow_ac _ _) ht
  have htc := (mem_shadow.mp hmem).1
  rw [card_insert_of_notMem hxt] at htc
  have hle' := card_le_card hsub
  omega

variable [Fintype α]

theorem TripleHub.pair_layer (h : TripleHub F Q x) (hl : Large 3 F)
    (hac : IsAC F) (hv : F.vcDim ≤ 3) (hq : 5 ≤ Q.card)
    (hbad : (shadow 3 F).card ≤ F.card) (hy : y ∈ Q) (hn : y ≠ x) :
    7 ≤ Q.card ∧ twins x y F = ((Q.erase x).erase y).powersetCard (Q.card-4) := by
  have hpaid := h.paid hv hy hn
  have hs : (cut x y F).shatterer ⊆ insert ∅ (cut x y (shadow 3 F)) := by
    intro S hS
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact mem_insert_self _ _
    exact mem_insert_of_mem (hpaid _ (mem_shatterer.mp hS) hne)
  have h1 := ((card_le_card_shatterer _).trans (card_le_card hs)).trans (card_insert_le _ _)
  have h2 := h.many hl hq hy hn
  have h3 := cut_identity hac x y
  have h4 := cut_identity (shadow_ac 3 F) x y
  have hne : (twins x y F).Nonempty := card_pos.mp (by omega)
  have hcut := projection_bound_paid hac hv hl (by decide) hpaid hne
  have hge : (twins x y (shadow 3 F)).card ≤ (twins x y F).card := by omega
  have hsub := shadow_twins (k := 2) hac x y
  obtain ⟨hle,hiff⟩ := dimension_two_shadow hne (twins_ac hac x y)
    (double_vc (project_vc hv x) y) (twins_rank hac hl x y)
  have hle' := card_le_card hsub
  have he := eq_of_subset_of_card_le hsub (hge.trans hle)
  obtain ⟨s,U,hs',hu,ht⟩ := hiff.mp (le_antisymm hle (hle'.trans hge))
  have hue : U = (Q.erase x).erase y := by
    apply Subset.antisymm
    · intro i hi
      obtain ⟨A,hA,hAU,hAc⟩ := exists_subsuperset_card_eq (n := s)
        (singleton_subset_iff.mpr hi) (by rw [card_singleton];omega) (by omega)
      obtain ⟨hxa,hya,ha,_⟩ := twins_lift hac
        (show A ∈ twins x y F from ht.symm ▸ mem_powersetCard.mpr ⟨hAU,hAc⟩)
      have hia := singleton_subset_iff.mp hA
      exact mem_erase.mpr ⟨fun e => hya (e ▸ hia),mem_erase.mpr
        ⟨fun e => hxa (e ▸ hia),h.2.1 _ ha (mem_insert_of_mem hia)⟩⟩
    · intro i hi
      obtain ⟨T,ht',hiT⟩ := mem_used.mp (h.link_subset hl hy hn hi)
      rw [← he] at ht'
      obtain ⟨_,A,ha,hTA⟩ := mem_shadow.mp ht'
      rw [ht] at ha
      exact (mem_powersetCard.mp ha).1 (hTA hiT)
  rw [hue,card_erase_of_mem (mem_erase.mpr ⟨hn,hy⟩),card_erase_of_mem h.1] at hu
  exact ⟨by omega,by rw [ht,hue,show Q.card-4 = s by omega]⟩
end VCShadow.Sections
