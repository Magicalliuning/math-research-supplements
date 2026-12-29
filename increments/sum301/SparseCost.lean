import Mathlib.Tactic

/-!
# Two packing inequalities for sparse repeated labels
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
namespace Sum301.Packing
open scoped Classical

def Single (v : ℕ → ℕ) (M i : ℕ) := ∀ j < M, v i = v j → i = j
noncomputable def Bad (v : ℕ → ℕ) (M n : ℕ) :=
  (Finset.range n).filter (fun i => ¬ Single v M i)

noncomputable def Starts (v : ℕ → ℕ) (M R n : ℕ) :=
  (Finset.range n).filter (fun i => R ≤ i ∧ i+1 < n ∧ Single v M i ∧ Single v M (i+1))

theorem enough_starts (v : ℕ → ℕ) (M R n : ℕ) :
    n ≤ (Starts v M R n).card + (R+1) + 2*(Bad v M n).card := by
  let E := Bad v M n
  have sub : Finset.range n ⊆
      Starts v M R n ∪ insert (n-1) (Finset.range R) ∪ E ∪ E.image Nat.pred := by
    intro i hi
    have lt := Finset.mem_range.mp hi
    by_cases low : i < R
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_insert_of_mem (Finset.mem_range.mpr low))))
    by_cases endpt : i+1 < n
    · by_cases h : Single v M i
      · by_cases g : Single v M (i+1)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hi,by omega,endpt,h,g⟩)))
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨i+1,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr endpt,g⟩,rfl⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,h⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_insert.mpr (Or.inl (by omega)))))
  have h := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add le_rfl (Finset.card_insert_le _ _))) le_rfl)) Finset.card_image_le))
  simp only [Finset.card_range,E] at h
  omega

/-- An adjacent pair of occupied sites must be paid for by a repeated
label in the neighboring triple. -/
theorem gaps (v : ℕ → ℕ) (M m : ℕ) (S : Finset ℕ)
    (inside : ∀ i ∈ S, i < m)
    (no : ∀ i ∈ S, i+1 ∈ S → Single v M (i-1) → Single v M i → Single v M (i+1) → False) :
    2*S.card ≤ m+2+3*(Bad v M m).card := by
  let T := S.image Nat.succ
  let E := Bad v M m
  have ht : T.card = S.card := Finset.card_image_of_injective _ Nat.succ_injective
  have hu : S ∪ T ⊆ Finset.range (m+1) := by
    intro j h
    rcases Finset.mem_union.mp h with h|h
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_lt (inside j h))
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_range.mpr (Nat.succ_lt_succ (inside _ hi))
  have hs : S ∩ T ⊆ E ∪ E.image Nat.succ ∪ E.image (fun i => i+2) ∪ {1} := by
    intro j h
    obtain ⟨hj,ht⟩ := Finset.mem_inter.mp h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
    by_cases h0 : i=0
    · exact Finset.mem_union_right _ (by simp [h0])
    apply Finset.mem_union_left
    by_cases h1 : Single v M (i-1)
    · by_cases h2 : Single v M i
      · have h3 := no i hi hj h1 h2
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (inside _ hj),h3⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (inside _ hi),h2⟩,rfl⟩))
    · have lm := inside _ hi
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨i-1,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h1⟩,by omega⟩)
  have h1 := Finset.card_le_card hu
  rw [Finset.card_range] at h1
  have h2 := (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add le_rfl Finset.card_image_le))
      Finset.card_image_le)) le_rfl))
  rw [Finset.card_singleton] at h2
  have eq := Finset.card_union_add_card_inter S T
  unfold E at h2
  omega

end Sum301.Packing
