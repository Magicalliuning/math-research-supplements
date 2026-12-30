import TradeRule

/-!
# A trade with prescribed starting coordinates

Each element of R in T can be swapped with a distinct element of Y
outside T. The nonzero upper moments see every pair. When no outside
element is used, all of R must be seen, and conversely.
-/
namespace VCShadow.FieldProof
open Finset
variable {K : Type*} [Field K] {α : Type*} [DecidableEq α]
    {l : Rule K α} {T R Y S : Finset α} {a b : α}

structure CubeRule (T R Y : Finset α) (l : Rule K α) : Prop where
  inside : supported l (T ∪ Y) T.card
  start : l (test K T) = 1
  detects : ∀ S : Finset α, l (test K S) ≠ 0 →
    R.card ≤ S.card ∧ (R ⊆ S ↔ S ⊆ T)

theorem CubeRule.add (h : CubeRule T R Y l) (hr : R ⊆ T)
    (ha : a ∉ T ∪ Y) (hb : b ∉ T ∪ Y) (hab : a ≠ b) :
    CubeRule (insert a T) (insert a R) (insert b Y) (diff l a b) := by
  have hat : a ∉ T := fun hh => ha (mem_union_left _ hh)
  have hbt : b ∉ T := fun hh => hb (mem_union_left _ hh)
  have har : a ∉ R := fun hh => hat (hr hh)
  refine ⟨?_,?_,?_⟩
  · rw [insert_union,union_insert,card_insert_of_notMem hat]
    exact h.inside.diff_support ha hb
  · rw [h.inside.eval_diff ha hb hab]
    simp [hab.symm,hbt,erase_insert hat,h.start]
  intro S hs
  rw [card_insert_of_notMem har]
  rcases h.inside.hits_one ha hb hab hs with ⟨hsa,_,hn⟩ | ⟨hsb,hna,hn⟩
  · obtain ⟨hc,he⟩ := h.detects _ hn
    have hz := card_erase_of_mem hsa
    have hp := card_pos.mpr (show S.Nonempty from ⟨a,hsa⟩)
    refine ⟨by omega,?_⟩
    rw [insert_subset_iff,and_iff_right hsa]
    constructor
    · intro hsub i hi
      exact mem_insert.mpr (or_iff_not_imp_left.mpr (fun hh =>
        he.mp (subset_erase.mpr ⟨hsub,har⟩) (mem_erase.mpr ⟨hh,hi⟩)))
    intro hsub
    apply Subset.trans _ (erase_subset a S)
    exact he.mpr (fun i hi => (mem_insert.mp (hsub (mem_erase.mp hi).2)).resolve_left
      (mem_erase.mp hi).1)
  obtain ⟨hc,_⟩ := h.detects _ hn
  have hz := card_erase_of_mem hsb
  have hp := card_pos.mpr (show S.Nonempty from ⟨b,hsb⟩)
  exact ⟨by omega,iff_of_false (fun hh => hna (hh (mem_insert_self _ _)))
    (fun hh => hbt ((mem_insert.mp (hh hsb)).resolve_left hab.symm))⟩

theorem cube_exists (K : Type*) [Field K] (hr : R ⊆ T) (hy : Disjoint T Y)
    (he : R.card = Y.card) : ∃ l : Rule K α, CubeRule T R Y l := by
  induction R using Finset.induction_on generalizing T Y with
  | empty =>
    have hy0 := card_eq_zero.mp he.symm
    subst Y
    refine ⟨LinearMap.proj T,?_,?_,?_⟩
    · intro f hf
      exact hf _ subset_union_left rfl
    · change test K T T = 1
      simp [test]
    intro S hs
    change test K S T ≠ 0 at hs
    exact ⟨Nat.zero_le _,iff_of_true (empty_subset _) (by simpa [test] using hs)⟩
  | @insert a R ha ih =>
    obtain ⟨hat,hrt⟩ := insert_subset_iff.mp hr
    rw [card_insert_of_notMem ha] at he
    obtain ⟨b,hby⟩ := card_pos.mp (show 0 < Y.card by omega)
    have hbt : b ∉ T := fun hh => disjoint_left.mp hy hh hby
    have hay : a ∉ Y := disjoint_left.mp hy hat
    have hab : a ≠ b := fun hh => hay (hh.symm ▸ hby)
    have hr' := subset_erase.mpr ⟨hrt,ha⟩
    have hy' := disjoint_of_subset_left (erase_subset a T)
      (disjoint_of_subset_right (erase_subset b Y) hy)
    obtain ⟨l,hl⟩ := ih hr' hy' (by rw [card_erase_of_mem hby];omega)
    have hx := hl.add hr' (a := a) (b := b) (by simp [hay]) (by simp [hbt]) hab
    rw [insert_erase hat,insert_erase hby] at hx
    exact ⟨_,hx⟩

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.cube_exists
