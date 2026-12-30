import RiseShadow

/-!
# Recording the earlier double coordinates

Every surviving trace has representatives of every pattern on I.
The smallest guaranteed size is attained at some representative.
We keep this information together with the available shadow faces.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F P G : Finset (Finset α)}
    {Q I X A : Finset α} {k n : ℕ} {x : α}

def Modes (F : Finset (Finset α)) (Q I X : Finset α) (n : ℕ) : Prop :=
  ∀ J ⊆ I, ∃ A ∈ F, Q ∩ A = X ∧ I ∩ A = J ∧ n ≤ A.card

structure ModeState (F : Finset (Finset α)) (Q I : Finset α) (k : ℕ)
    (P G : Finset (Finset α)) : Prop where
  apart : Disjoint Q I
  rows : ∀ X ∈ P, ∃ A ∈ F, Q ∩ A = X ∧ Supply I.card k G X A ∧ Modes F Q I X A.card

def Jump (F : Finset (Finset α)) (Q I : Finset α) (x : α) : Prop :=
  ∃ X, x ∉ X ∧ (∃ A ∈ F, Q ∩ A = X ∧ A.card = X.card + I.card) ∧
    Modes F Q I X (X.card + I.card) ∧ Modes F Q I (insert x X) (X.card + I.card + 1)

structure Pattern (d : ℕ) (F : Finset (Finset α)) (Q I : Finset α) : Prop where
  live : Q.Nonempty
  apart : Disjoint Q I
  small : I.card < d
  jumps : ∀ x ∈ Q, Jump F Q I x

theorem ModeState.basic (h : ModeState F Q I k P G) : State F Q I.card k P G := by
  intro X hx
  obtain ⟨A,ha,he,hs,_⟩ := h.rows X hx
  exact ⟨A,ha,he,hs⟩

theorem start_modes (k : ℕ) (F : Finset (Finset α)) (Q : Finset α) :
    ModeState F Q ∅ k (traces Q F) (traces Q (shadow k F)) := by
  refine ⟨by simp,?_⟩
  intro X hx
  obtain ⟨A,ha,he,hs⟩ := initial_state k F Q X hx
  refine ⟨A,ha,he,hs,?_⟩
  intro J hj
  exact ⟨A,ha,he,by rw [subset_empty.mp hj,empty_inter],le_rfl⟩

theorem projected_eq (he : Q ∩ A = X) (x : α) : Q.erase x ∩ A = X.erase x := by
  rw [← he]
  ext i
  simp only [mem_inter,mem_erase]
  tauto

theorem ModeState.project (h : ModeState F Q I k P G) (x : α) :
    ModeState F (Q.erase x) I k (Sections.project x P) (Sections.project x G) := by
  refine ⟨disjoint_of_subset_left (erase_subset _ _) h.apart,?_⟩
  intro X hx
  obtain ⟨U,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨A,ha,he,hs,hm⟩ := h.rows U hu
  refine ⟨A,ha,projected_eq he x,hs.project x,?_⟩
  intro J hj
  obtain ⟨B,hb,hB,hi,hc⟩ := hm J hj
  exact ⟨B,hb,projected_eq hB x,hi,hc⟩

theorem Modes.weaken (h : Modes F Q I X n) {m : ℕ} (hle : m ≤ n) :
    Modes F Q I X m := by
  intro J hj
  obtain ⟨A,ha,he,hi,hc⟩ := h J hj
  exact ⟨A,ha,he,hi,hle.trans hc⟩

theorem combine_modes (hx : x ∈ Q) (hn : x ∉ X) (h0 : Modes F Q I X n)
    (h1 : Modes F Q I (insert x X) n) :
    Modes F (Q.erase x) (insert x I) X n := by
  intro J hj
  have hs := subset_insert_iff.mp hj
  by_cases hxj : x ∈ J
  · obtain ⟨A,ha,he,hi,hc⟩ := h1 _ hs
    have hxa := (mem_inter.mp (he.symm.subset (mem_insert_self _ _))).2
    exact ⟨A,ha,(projected_eq he x).trans (erase_insert hn),
      by rw [insert_inter_of_mem hxa,hi,insert_erase hxj],hc⟩
  obtain ⟨A,ha,he,hi,hc⟩ := h0 _ hs
  have hxa : x ∉ A := fun hh => hn (he.subset (mem_inter.mpr ⟨hx,hh⟩))
  exact ⟨A,ha,(projected_eq he x).trans (erase_eq_of_notMem hn),
    by rw [insert_inter_of_notMem hxa,hi,erase_eq_of_notMem hxj],hc⟩

theorem ModeState.double (h : ModeState F Q I (k+1) P G) (hx : x ∈ Q)
    (hno : ¬ Jump F Q I x) :
    ModeState F (Q.erase x) (insert x I) k (Sections.double x P) (Sections.double x G) := by
  have hxi := disjoint_left.mp h.apart hx
  refine ⟨disjoint_insert_right.mpr ⟨notMem_erase _ _,
    disjoint_of_subset_left (erase_subset _ _) h.apart⟩,?_⟩
  intro X hX
  obtain ⟨hxn,h0,h1⟩ := mem_double.mp hX
  obtain ⟨A,ha,hA,hsA,hmA⟩ := h.rows _ h0
  obtain ⟨B,hb,hB,hsB,hmB⟩ := h.rows _ h1
  have hc := card_insert_of_notMem hxn
  have hi := card_insert_of_notMem hxi
  have hle := hsB.1
  have hlt : X.card+I.card < A.card := by
    have := hsA.1
    by_contra! hge
    exact hno ⟨X,hxn,⟨A,ha,hA,by omega⟩,hmA.weaken (by omega),hmB.weaken (by omega)⟩
  have aux (V : Finset α) (hv : V.card ≤ A.card) (hv' : V.card ≤ B.card)
      (hv0 : X.card + I.card < V.card) :
      Supply (insert x I).card k (Sections.double x G) X V ∧
        Modes F (Q.erase x) (insert x I) X V.card := by
    refine ⟨⟨by omega,?_⟩,combine_modes hx hxn (hmA.weaken hv) (hmB.weaken hv')⟩
    intro Y hy hcy hh
    have hxy : x ∉ Y := fun h' => hxn (hy h')
    exact mem_double.mpr ⟨hxy,hsA.2 Y hy (by omega) (by omega),
      hsB.2 _ (insert_subset_insert _ hy)
        (by rw [card_insert_of_notMem hxy];omega) (by rw [card_insert_of_notMem hxy];omega)⟩
  rcases le_total A.card B.card with hab | hba
  · exact ⟨A,ha,(projected_eq hA x).trans (erase_eq_of_notMem hxn),aux A le_rfl hab hlt⟩
  exact ⟨B,hb,(projected_eq hB x).trans (erase_insert hxn),aux B hba le_rfl (by omega)⟩

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.ModeState.double
