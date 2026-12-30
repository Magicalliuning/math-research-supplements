import ModeExcess

/-!
# Restoring an exchanged endpoint as an additional double coordinate
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {Q I R X : Finset α} {d k n : ℕ} {x y : α}

theorem Modes.restore (h : Modes (twins x y F) Q I X n)
    (hac : IsAC F) (hx : x ∉ Q ∪ I) (hy : y ∉ Q ∪ I) :
    Modes F Q (insert y I) X (n+1) := by
  intro J hj
  obtain ⟨A,ha,hqa,hia,hc⟩ := h _ (subset_insert_iff.mp hj)
  obtain ⟨hxa,hya,h1,h2,hxy⟩ := (twins_iff hac).mp ha
  obtain ⟨hxq,hxi⟩ := not_or.mp (mt mem_union.mpr hx)
  obtain ⟨hyq,_⟩ := not_or.mp (mt mem_union.mpr hy)
  by_cases hyj : y ∈ J
  · exact ⟨_,h2,(inter_insert_of_notMem hyq).trans hqa,
      by rw [← insert_inter_distrib,hia,insert_erase hyj],
      by rw [card_insert_of_notMem hya];omega⟩
  have hxi' : x ∉ insert y I := by simp [hxy,hxi]
  exact ⟨_,h1,(inter_insert_of_notMem hxq).trans hqa,
    by rw [inter_insert_of_notMem hxi',insert_inter_of_notMem hya,hia,erase_eq_of_notMem hyj],
    by rw [card_insert_of_notMem hxa];omega⟩

theorem Pattern.exchange (h : Pattern k (twins x y F) Q I) (hac : IsAC F) :
    x ∉ Q ∪ insert y I ∧ y ∉ Q ∧ Pattern (k+1) F Q (insert y I) := by
  have hn (z : α) (hz : z ∈ Q ∪ I) : z ≠ x ∧ z ≠ y ∧ x ≠ y := by
    obtain ⟨A,ha,hza⟩ := mem_used.mp (h.used hz)
    obtain ⟨hx,hy,_,_,hne⟩ := (twins_iff hac).mp ha
    exact ⟨fun hh => hx (hh ▸ hza),fun hh => hy (hh ▸ hza),hne⟩
  obtain ⟨i,hi⟩ := h.live
  have hx : x ∉ Q ∪ I := fun hh => (hn x hh).1 rfl
  have hy : y ∉ Q ∪ I := fun hh => (hn y hh).2.1 rfl
  have hxy := (hn i (mem_union_left _ hi)).2.2
  have hyq : y ∉ Q := fun hh => hy (mem_union_left _ hh)
  have hyi : y ∉ I := fun hh => hy (mem_union_right _ hh)
  have hcard := card_insert_of_notMem hyi
  have hs := h.small
  refine ⟨by rw [union_insert];simp [hxy,hx],hyq,h.live,disjoint_insert_right.mpr
    ⟨hyq,h.apart⟩,by omega,?_⟩
  intro z hz
  obtain ⟨U,hzU,⟨A,ha,hA,hc⟩,h0,h1⟩ := h.jumps z hz
  obtain ⟨_,hya,_,hAy⟩ := twins_lift hac ha
  exact ⟨U,hzU,⟨_,hAy,(inter_insert_of_notMem hyq).trans hA,
    by rw [card_insert_of_notMem hya,hc,hcard];omega⟩,
    (h0.restore hac hx hy).weaken (by omega),(h1.restore hac hx hy).weaken (by omega)⟩

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.Pattern.exchange
