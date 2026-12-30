import TruthColumns
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin

/-! Comparison and finite-set interpretation of columns. -/
namespace VCShadow.Column

def below (n : ℕ) (l r : List ℕ) : ℕ :=
  allCols n ((List.range (l.length+1)).map fun k =>
    neg n (threshold n l k) ||| threshold n r k)

variable {i n : ℕ}

theorem below_test (hi : i < 2^n) (l r : List ℕ) :
    (below n l r).testBit i = true ↔ count i l ≤ count i r := by
  unfold below
  rw [allCols_test hi]
  constructor
  · intro hall
    have he := hall _ (List.mem_map_of_mem (f := fun k =>
      neg n (threshold n l k) ||| threshold n r k)
      (show count i l ∈ List.range (l.length+1) from List.mem_range.mpr
        (Nat.lt_succ_of_le (List.length_filter_le _ _))))
    rw [Nat.testBit_or,neg_test hi,(threshold_test hi l _).mpr le_rfl] at he
    exact (threshold_test hi r _).mp (by simpa using he)
  intro h x hx
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hx
  rw [Nat.testBit_or,neg_test hi,Bool.or_eq_true]
  by_cases hh : k ≤ count i l
  · exact Or.inr ((threshold_test hi r k).mpr (hh.trans h))
  left
  cases hx : (threshold n l k).testBit i
  · rfl
  exact (hh ((threshold_test hi l k).mp hx)).elim

theorem count_append (i : ℕ) (l r : List ℕ) :
    count i (l ++ r) = count i l + count i r := by simp [count]

theorem count_cons (i x : ℕ) (l : List ℕ) :
    count i (x::l) = (if x.testBit i then 1 else 0) + count i l := by
  cases h : x.testBit i <;> simp [count,h,Nat.add_comm]

theorem below_plus (hi : i < 2^n) (l r : List ℕ) :
    (below n (ones n :: l) r).testBit i = true ↔ count i l < count i r := by
  rw [below_test hi,count_cons,ones_test,if_pos (decide_eq_true hi),Nat.add_comm]
  exact Iff.rfl

theorem count_map {β : Type*} [DecidableEq β]
    (l : List β) (hn : l.Nodup) (f : β → ℕ)
    (p : β → Prop) [DecidablePred p] (hf : ∀ x ∈ l, (f x).testBit i = true ↔ p x) :
    count i (l.map f) = (l.toFinset.filter p).card := by
  induction l with
  | nil => simp [count]
  | cons a t ih =>
    obtain ⟨hna,ht⟩ := List.nodup_cons.mp hn
    rw [List.map_cons,count_cons,List.toFinset_cons,Finset.filter_insert,
      ih ht (fun x hx => hf x (List.mem_cons_of_mem _ hx))]
    by_cases h : p a
    · rw [if_pos ((hf _ (List.mem_cons_self)).mpr h),if_pos h,
        Finset.card_insert_of_notMem (by simp [hna]),Nat.add_comm]
    rw [if_neg (mt (hf _ List.mem_cons_self).mp h),if_neg h,Nat.zero_add]

end VCShadow.Column
#print axioms VCShadow.Column.below_test
