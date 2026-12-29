import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Free positions and endpoints with sorted displacements.
Liuning Peng with OpenAI Codex. Inspired by the prescribed-sums algorithm
of Chen, Fu, Wang and Zhou (Taiwanese J. Math. 2005, Theorem 1.1).
-/
open Finset
namespace PrescribedSums

def before (S : Finset ℕ) (k : ℕ) : ℕ := (S.filter (· < k)).card
def after (S : Finset ℕ) (k : ℕ) : ℕ := (S.filter (k ≤ ·)).card
def free (S : Finset ℕ) (k : ℕ) : ℕ := ((range k) \ S).card

lemma parts (S : Finset ℕ) (k : ℕ) : before S k + after S k = S.card := by
  simpa only [before,after,not_lt] using card_filter_add_card_filter_not (s:=S) (· < k)

lemma slots (S : Finset ℕ) (k : ℕ) : free S k + before S k = k := by
  have e : S.filter (· < k) = range k ∩ S := by ext; simp [and_comm]
  unfold before free
  rw [e,card_sdiff_add_card_inter,card_range]

lemma before_succ (S : Finset ℕ) (k : ℕ) :
    before S (k+1) = before S k + if k ∈ S then 1 else 0 := by
  by_cases h : k ∈ S
  · have e : S.filter (· < k+1) = insert k (S.filter (· < k)) := by
      ext i; simp [le_iff_lt_or_eq]; grind
    rw [before,e,card_insert_of_notMem (by simp),if_pos h,before]
  · have e : S.filter (· < k+1) = S.filter (· < k) := by
      ext i; simp; grind
    rw [before,e,if_neg h,before,add_zero]

lemma ext_after {S T : Finset ℕ} (h : ∀ k, after S k = after T k) : S = T := by
  ext k
  have a := before_succ S k
  have b := before_succ T k
  have hs := parts S k
  have ht := parts T k
  have hs' := parts S (k+1)
  have ht' := parts T (k+1)
  have := h k
  have := h (k+1)
  split_ifs at a b <;> first | tauto | omega

lemma free_mono (S : Finset ℕ) : Monotone (free S) := by
  intro i j ij
  exact card_le_card (sdiff_subset_sdiff (range_mono ij) (Subset.refl _))

lemma available (S : Finset ℕ) (i : ℕ) : ∃ k, i < free S (k+1) := by
  refine ⟨i+S.card,?_⟩
  have := slots S (i+S.card+1)
  have := parts S (i+S.card+1)
  omega

def slot (S : Finset ℕ) (i : ℕ) := Nat.find (available S i)

lemma slot_spec (S : Finset ℕ) (i : ℕ) :
    free S (slot S i) = i ∧ slot S i ∉ S ∧ free S (slot S i + 1) = i+1 := by
  have hi : i < free S (slot S i + 1) := Nat.find_spec (available S i)
  have le : free S (slot S i) ≤ i := by
    by_cases z : slot S i = 0
    · simp [z,free]
    · have v := Nat.find_min (available S i) (show slot S i - 1 < slot S i by omega)
      rw [Nat.sub_add_cancel (by omega)] at v
      omega
  have s := slots S (slot S i)
  have t := slots S (slot S i+1)
  rw [before_succ] at t
  split_ifs at t with ht
  · omega
  · exact ⟨by omega,ht,by omega⟩

lemma earlier (S : Finset ℕ) (i k : ℕ) :
    slot S i < k ↔ i + before S k < k := by
  have := slots S k
  constructor
  · intro lt
    have h := free_mono S (show slot S i + 1 ≤ k by omega)
    rw [(slot_spec S i).2.2] at h
    omega
  · intro h
    by_contra! bad
    have e := free_mono S bad
    rw [(slot_spec S i).1] at e
    omega

lemma slot_le (S : Finset ℕ) (i : ℕ) : slot S i ≤ i + S.card := by
  have := slots S (slot S i)
  have := parts S (slot S i)
  have := (slot_spec S i).1
  omega

lemma slot_strict (S : Finset ℕ) : StrictMono (slot S) := by
  intro i j ij
  rw [earlier]
  have := slots S (slot S j)
  have := (slot_spec S j).1
  omega

variable {a : ℕ}

def route (u : Fin a → ℕ) (S : Finset ℕ) :=
  univ.image fun i => slot S i.val + u i

def tailCount (u : Fin a → ℕ) (l : ℕ) := (univ.filter fun i => l ≤ u i).card

lemma start_strict {u : Fin a → ℕ} (hu : Monotone u) (S : Finset ℕ) :
    StrictMono (fun i : Fin a => slot S i.val + u i) := by
  intro i j lt
  exact Nat.add_lt_add_of_lt_of_le (slot_strict S lt) (hu lt.le)

lemma route_card {u : Fin a → ℕ} (hu : Monotone u) (S : Finset ℕ) :
    (route u S).card = a := by
  rw [route,card_image_of_injective _ (start_strict hu S).injective,card_univ,Fintype.card_fin]

lemma after_route {u : Fin a → ℕ} (hu : Monotone u) (S : Finset ℕ) (l : ℕ) :
    after (route u S) l = tailCount (fun i => slot S i.val + u i) l := by
  rw [after,route,filter_image,card_image_of_injective _ (start_strict hu S).injective]
  rfl

lemma tail_le (u : Fin a → ℕ) (l : ℕ) : tailCount u l ≤ a := by
  simpa [tailCount] using card_filter_le (univ : Finset (Fin a)) (fun i => l ≤ u i)

lemma tail_iff {u : Fin a → ℕ} (hu : Monotone u) (l w : ℕ) (hw : w < a) :
    tailCount u l ≤ w ↔ u ⟨a-1-w,by omega⟩ < l := by
  let j : Fin a := ⟨a-1-w,by omega⟩
  change _ ↔ u j < l
  have h (k : ℕ) (hk : k ≤ a) :
      (univ.filter fun i : Fin a => k ≤ i.val).card = a-k := by
    by_cases kk : k = a
    · have e : (univ.filter fun i : Fin a => k ≤ i.val) = ∅ := by ext; simp; omega
      rw [e,card_empty]; omega
    have e : (univ.filter fun i : Fin a => k ≤ i.val) =
        (Finset.Ici (⟨k,by omega⟩ : Fin a)) := by
      ext; simp [Fin.le_def]
    rw [e,Fin.card_Ici]
  constructor
  · intro H
    by_contra! ge
    have le : a-j.val ≤ tailCount u l := by
      rw [← h _ j.isLt.le]
      apply card_le_card
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _, ge.trans (hu (mem_filter.mp hi).2)⟩
    dsimp [j] at le; omega
  · intro H
    have le : tailCount u l ≤ a-(j.val+1) := by
      rw [← h _ j.isLt]
      apply card_le_card
      intro i hi
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      by_contra! bad
      have := hu (show i ≤ j from Nat.le_of_lt_succ bad)
      have := (mem_filter.mp hi).2
      omega
    dsimp [j] at le; omega

end PrescribedSums
