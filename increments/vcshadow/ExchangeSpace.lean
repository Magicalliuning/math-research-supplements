import TruncatedLayer

/-!
# Matching the supports of two exact exchanges at a common endpoint

Only the edges of the specified member B are used. No assumption
on exchanges outside B is made.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {B : Finset α}
    {x y z w : α} {k : ℕ}

def space (F : Finset (Finset α)) (x y : α) :=
  insert x (insert y (usedPoints (twins x y F)))

theorem exchange_symm (hac : IsAC F) (x y : α) :
    twins x y F = twins y x F := by
  ext T
  rw [twins_iff hac,twins_iff hac]
  simp only [ne_comm (a := x)]
  tauto

theorem exact_symm (hac : IsAC F) (h : ExactSwap k F x y) : ExactSwap k F y x := by
  refine ⟨nbr_symm.mp h.edge,?_,?_⟩
  · rw [exchange_symm hac y x];exact h.full
  rw [exchange_symm hac y x,exchange_symm (shadow_ac _ _) y x]
  exact h.allFaces

theorem space_symm (hac : IsAC F) (x y : α) : space F x y = space F y x := by
  unfold space
  rw [exchange_symm hac x y,insert_comm x y]

theorem space_size (h : ExactSwap k F x y) (hac : IsAC F) :
    ∃ s : ℕ, k < s ∧ (space F x y).card = s+k+2 ∧
      twins x y F = (((space F x y).erase x).erase y).powersetCard s := by
  obtain ⟨s,Q,hs,hq,he⟩ := h.full
  have hQ : Q = usedPoints (twins x y F) := by
    refine Subset.antisymm ?_ ?_
    · intro i hi
      obtain ⟨A,hA,hAQ,hAc⟩ := exists_subsuperset_card_eq (n := s) (singleton_subset_iff.mpr hi)
        (by rw [card_singleton];omega) (by omega)
      exact mem_used.mpr ⟨A,he.symm ▸ mem_powersetCard.mpr ⟨hAQ,hAc⟩,
        singleton_subset_iff.mp hA⟩
    intro i hi
    obtain ⟨A,ha,hi'⟩ := mem_used.mp hi
    rw [he] at ha
    exact (mem_powersetCard.mp ha).1 hi'
  have hxy := (mem_nbr.mp h.edge).1.symm
  have hx : x ∉ Q := by
    intro hi
    obtain ⟨A,ha,hi'⟩ := mem_used.mp (hQ.subset hi)
    exact (twins_lift hac ha).1 hi'
  have hy : y ∉ Q := by
    intro hi
    obtain ⟨A,ha,hi'⟩ := mem_used.mp (hQ.subset hi)
    exact (twins_lift hac ha).2.1 hi'
  unfold space
  have hn : x ∉ insert y Q := by simp [hx,hxy]
  rw [← hQ,card_insert_of_notMem hn,card_insert_of_notMem hy,erase_insert hn,erase_insert hy]
  exact ⟨s,hs,by omega,he⟩

theorem inside_space (h : ExactSwap k F x y) (hk : 1 ≤ k)
    (hl : Large (k+1) F) (hb : B ∈ F) (hx : x ∈ B) (hy : y ∈ B) :
    B ⊆ space F x y := by
  intro i hi
  by_cases hix : i = x
  · exact mem_insert.mpr (Or.inl hix)
  by_cases hiy : i = y
  · exact mem_insert_of_mem (mem_insert.mpr (Or.inl hiy))
  exact mem_insert_of_mem (mem_insert_of_mem
    (h.in_support hk hl (in_pair.mpr ⟨B,hb,hx,hy,hi⟩) hix hiy))

theorem space_sub (h : ExactSwap k F x y) (h' : ExactSwap k F x z)
    (hk : 1 ≤ k) (hac : IsAC F) (hl : Large (k+1) F) (hb : B ∈ F)
    (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) :
    space F x y ⊆ space F x z := by
  by_cases he : z = y
  · subst z;exact Subset.rfl
  have hz' := h.in_support hk hl (in_pair.mpr ⟨B,hb,hx,hy,hz⟩) (mem_nbr.mp h'.edge).1 he
  have hb' := inside_space h' hk hl hb hx hz
  intro i hi
  rcases mem_insert.mp hi with rfl | hi
  · exact hb' hx
  rcases mem_insert.mp hi with rfl | hi
  · exact hb' hy
  obtain ⟨A,ha,hxa,hza,hia⟩ := h.joint hk hac hz' hi
  exact inside_space h' hk hl ha hxa hza hia

theorem space_eq (h : ExactSwap k F x y) (h' : ExactSwap k F x z)
    (hk : 1 ≤ k) (hac : IsAC F) (hl : Large (k+1) F) (hb : B ∈ F)
    (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) :
    space F x y = space F x z :=
  Subset.antisymm (space_sub h h' hk hac hl hb hx hy hz)
    (space_sub h' h hk hac hl hb hx hz hy)

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.space_eq
