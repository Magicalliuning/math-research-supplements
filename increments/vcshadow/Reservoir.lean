import IntervalBridge

/-!
# Tracking the number of available deleted points through sections

After t double sections, the remaining target order is k, with
d = t + k. A trace X retains a witness A and can pay every subface Y
with |Y| ≤ k for which the missing k-|Y| points can be taken from the
|A|-t-|X| available positions. A projection releases a further position.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F P G : Finset (Finset α)}
    {Q X Y A : Finset α} {t k : ℕ} {x : α}

def Supply (t k : ℕ) (G : Finset (Finset α)) (X A : Finset α) : Prop :=
  X.card + t ≤ A.card ∧ ∀ Y ⊆ X, Y.card ≤ k →
    k + t + X.card ≤ A.card + Y.card → Y ∈ G

def State (F : Finset (Finset α)) (Q : Finset α) (t k : ℕ)
    (P G : Finset (Finset α)) : Prop :=
  ∀ X ∈ P, ∃ A ∈ F, Q ∩ A = X ∧ Supply t k G X A

theorem initial_state (k : ℕ) (F : Finset (Finset α)) (Q : Finset α) :
    State F Q 0 k (traces Q F) (traces Q (shadow k F)) := by
  intro X hx
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
  refine ⟨A,ha,rfl,by simpa using (card_le_card (inter_subset_right : Q ∩ A ⊆ A)),?_⟩
  intro Y hy hc hh
  have hs := card_sdiff_add_card_inter A Q
  rw [inter_comm] at hs
  exact complete_trace hy hc (by omega) ha

theorem Supply.project (h : Supply t k G X A) (x : α) :
    Supply t k (Sections.project x G) (X.erase x) A := by
  refine ⟨(Nat.add_le_add_right (card_le_card (erase_subset x X)) t).trans h.1,?_⟩
  intro Y hy hc hh
  obtain ⟨hxy,hny⟩ := subset_erase.mp hy
  apply mem_project.mpr
  refine ⟨hny,?_⟩
  by_cases hx : x ∈ X
  · rw [card_erase_of_mem hx] at hh
    rcases hc.eq_or_lt with he | ht
    · exact Or.inl (h.2 Y hxy hc (by have := h.1;omega))
    exact Or.inr (h.2 _ (insert_subset_iff.mpr ⟨hx,hxy⟩)
      (by rw [card_insert_of_notMem hny];omega) (by rw [card_insert_of_notMem hny];omega))
  rw [erase_eq_of_notMem hx] at hh
  exact Or.inl (h.2 Y hxy hc hh)

theorem State.project (h : State F Q t k P G) (x : α) :
    State F (Q.erase x) t k (Sections.project x P) (Sections.project x G) := by
  intro X hx
  obtain ⟨U,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨B,hb,he,hs⟩ := h U hu
  refine ⟨B,hb,?_,hs.project x⟩
  rw [← he]
  ext i
  simp only [mem_inter,mem_erase]
  tauto

def Rise (F : Finset (Finset α)) (Q : Finset α) (t : ℕ) (x : α) : Prop :=
  ∃ A ∈ F, ∃ B ∈ F, x ∉ A ∧ Q ∩ B = insert x (Q ∩ A) ∧
    (A \ Q).card = t ∧ A.card < B.card

theorem State.double (h : State F Q t (k+1) P G) (hx : x ∈ Q)
    (hn : ¬ Rise F Q t x) :
    State F (Q.erase x) (t+1) k (Sections.double x P) (Sections.double x G) := by
  intro X hX
  obtain ⟨hxn,h0,h1⟩ := mem_double.mp hX
  obtain ⟨A,ha,hA,hsA⟩ := h _ h0
  obtain ⟨B,hb,hB,hsB⟩ := h _ h1
  have hxA : x ∉ A := fun hh => hxn (hA.subset (mem_inter.mpr ⟨hx,hh⟩))
  have hc := card_insert_of_notMem hxn
  have hle := hsB.1
  have hlt : X.card+t < A.card := by
    have := hsA.1
    by_contra! hge
    have hsize := card_sdiff_add_card_inter A Q
    rw [inter_comm,hA] at hsize
    exact hn ⟨A,ha,B,hb,hxA,by rw [hA,hB],by omega,by omega⟩
  have he (V : Finset α) (hv : V.card ≤ A.card) (hv' : V.card ≤ B.card)
      (hv0 : X.card+t < V.card) : Supply (t+1) k (Sections.double x G) X V := by
    refine ⟨by omega,?_⟩
    intro Y hy hcy hh
    have hxy : x ∉ Y := fun hi => hxn (hy hi)
    exact mem_double.mpr ⟨hxy,hsA.2 Y hy (by omega) (by omega),
      hsB.2 _ (insert_subset_insert _ hy)
        (by rw [card_insert_of_notMem hxy];omega) (by rw [card_insert_of_notMem hxy];omega)⟩
  rcases le_total A.card B.card with hab | hba
  · refine ⟨A,ha,?_,he A le_rfl hab hlt⟩
    ext i
    rw [← hA]
    by_cases hi : i = x
    · simp [hi,hxA]
    simp [hi]
  refine ⟨B,hb,?_,he B hba le_rfl (by omega)⟩
  have he' : Q.erase x ∩ B = (Q ∩ B).erase x := by
    ext i
    simp only [mem_inter,mem_erase]
    tauto
  rw [he',hB,erase_insert hxn]

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.initial_state
#print axioms VCShadow.FieldProof.State.double
