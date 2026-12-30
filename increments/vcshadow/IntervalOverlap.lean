import IntervalTransfer

/-!
# Equal trace supports in two adjacent ranks

A projection with strictly too many traces needs upper members fully
inside the projection and lower traces covering exactly the same
support. Each selected lower trace has no upper preimage.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F P : Finset (Finset α)} {Q R X Y : Finset α}
    {m d : ℕ}

def lowOnly (m : ℕ) (F : Finset (Finset α)) (Q Y : Finset α) : Prop :=
  (∃ A ∈ F, A.card = m ∧ Q ∩ A = Y) ∧ ∀ A ∈ F, Q ∩ A = Y → A.card = m

theorem ShortOf.adjacent (h : ShortOf F Q X Y)
    (hr : ∀ A ∈ F, A.card = m ∨ A.card = m+1)
    (hx : X ∈ traces Q F) (hy : Y ∈ traces Q F) :
    X ∈ upper m F ∧ X ⊆ Q ∧ lowOnly m F Q Y := by
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨B,hb,he⟩ := mem_image.mp hy
  have hc := h B hb he
  have hl := card_le_card (show Q ∩ A ⊆ A from inter_subset_right)
  have hA := hr A ha
  have hB := hr B hb
  have h' := eq_of_subset_of_card_le (show Q ∩ A ⊆ A from inter_subset_right) (by omega)
  refine ⟨h'.symm ▸ upper_iff.mpr ⟨ha,by omega⟩,inter_subset_left,⟨B,hb,by omega,he⟩,?_⟩
  intro C hC he'
  have := h C hC he'
  have := hr C hC
  omega

structure CommonTraces (m : ℕ) (F : Finset (Finset α)) (Q R : Finset α) : Prop where
  live : R.Nonempty
  inside : R ⊆ Q
  top : ∀ i ∈ R, ∃ A ∈ upper m F, A ⊆ R ∧ i ∈ A
  low : ∀ i ∈ R, ∃ Y ⊆ R, i ∈ Y ∧ lowOnly m F Q Y

theorem Conflicts.common (h : Conflicts F Q P)
    (hr : ∀ A ∈ F, A.card = m ∨ A.card = m+1) (hp : P ⊆ traces Q F) :
    CommonTraces m F Q (usedPoints P) := by
  have hull (A : Finset α) (ha : A ∈ P) : A ⊆ Q := by
    obtain ⟨B,_,rfl⟩ := mem_image.mp (hp ha)
    exact inter_subset_left
  refine ⟨h.1,?_,?_,?_⟩
  · intro i hi
    obtain ⟨A,ha,hia⟩ := mem_used.mp hi
    exact hull A ha hia
  · intro i hi
    obtain ⟨A,ha,B,hb,hia,_,hh⟩ := h.2 i hi
    exact ⟨A,(hh.adjacent hr (hp ha) (hp hb)).1,in_used ha,hia⟩
  intro i hi
  obtain ⟨A,ha,B,hb,_,hib,hh⟩ := h.2 i hi
  exact ⟨B,in_used hb,hib,(hh.adjacent hr (hp ha) (hp hb)).2.2⟩

theorem common_traces_excess [Fintype α] (hdm : d ≤ m) (hv : F.vcDim ≤ d)
    (hr : ∀ A ∈ F, A.card = m ∨ A.card = m+1) (he : Excess d F Q) :
    ∃ R, CommonTraces m F Q R := by
  obtain ⟨P,hp,h⟩ := interval_excess hv (fun A ha => by have := hr A ha;omega) he
  exact ⟨_,h.common hr hp⟩

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.Conflicts.common
#print axioms VCShadow.FieldProof.common_traces_excess
