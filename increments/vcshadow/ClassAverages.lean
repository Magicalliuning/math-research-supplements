import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

/-!
# Integer class averages and threshold cuts

A common multiple lets us use finite sums instead of real integration.
The factorial is only a proof device. No factorial-size enumeration
is required when using the resulting quotient criterion.
-/
namespace VCShadow.Hall
open Finset
variable {α ι : Type*} [DecidableEq ι] {L S : Finset α} {a : α}
    {c : α → ι} {m : ℕ} {j : ι}

def part (L : Finset α) (c : α → ι) (j : ι) := L.filter fun a => c a = j

def weight (m : ℕ) (L S : Finset α) (c : α → ι) (j : ι) :=
  (m.factorial / (part L c j).card) * (part S c j).card

def level (L : Finset α) (c : α → ι) (w : ι → ℕ) (t : ℕ) :=
  L.filter fun a => t < w (c a)

def Whole (L S : Finset α) (c : α → ι) : Prop :=
  S ⊆ L ∧ ∀ a ∈ L, ∀ b ∈ L, c a = c b → a ∈ S → b ∈ S

theorem mem_part : a ∈ part L c j ↔ a ∈ L ∧ c a = j := mem_filter

theorem part_mono (hs : S ⊆ L) (c : α → ι) (j : ι) : part S c j ⊆ part L c j :=
  fun _ h => mem_part.mpr ⟨hs (mem_part.mp h).1,(mem_part.mp h).2⟩

theorem weight_mul (hm : L.card ≤ m) (hs : S ⊆ L) (c : α → ι) (j : ι) :
    weight m L S c j * (part L c j).card = m.factorial * (part S c j).card := by
  unfold weight
  rcases (part L c j).eq_empty_or_nonempty with he | hn
  · have hh := subset_empty.mp ((part_mono hs c j).trans he.subset)
    rw [he,hh,card_empty,mul_zero,mul_zero]
  have hd := Nat.dvd_factorial (card_pos.mpr hn)
    ((card_filter_le _ _).trans hm)
  rw [mul_right_comm,Nat.div_mul_cancel hd]

theorem weight_le (hm : L.card ≤ m) (hs : S ⊆ L) (ha : a ∈ L) (c : α → ι) :
    weight m L S c (c a) ≤ m.factorial := by
  have hp := card_pos.mpr (show (part L c (c a)).Nonempty from
    ⟨a,mem_part.mpr ⟨ha,rfl⟩⟩)
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [weight_mul hm hs]
  exact Nat.mul_le_mul_left _ (card_le_card (part_mono hs _ _))

theorem weight_sum (hm : L.card ≤ m) (hs : S ⊆ L) (c : α → ι) :
    (∑ a ∈ L, weight m L S c (c a)) = m.factorial * S.card := by
  have hmap : (S : Set α).MapsTo c (L.image c) := fun _ ha => mem_image_of_mem _ (hs ha)
  have hh := card_eq_sum_card_fiberwise hmap
  rw [← sum_fiberwise_of_maps_to' (s := L) (t := L.image c) (g := c)
    (fun _ ha => mem_image_of_mem _ ha),hh,mul_sum]
  refine sum_congr rfl ?_
  intro i _
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact weight_mul hm hs c i

omit [DecidableEq ι] in
theorem level_whole (L : Finset α) (c : α → ι) (w : ι → ℕ) (t : ℕ) :
    Whole L (level L c w t) c := by
  refine ⟨filter_subset _ _,?_⟩
  intro i _ k hk he hi
  exact mem_filter.mpr ⟨hk,he ▸ (mem_filter.mp hi).2⟩

theorem levels_sum (hm : L.card ≤ m) (hs : S ⊆ L) (c : α → ι) :
    (∑ t ∈ range m.factorial, (level L c (weight m L S c) t).card) =
      m.factorial * S.card := by
  let w := weight m L S c
  have hh (t : ℕ) : (level L c w t).card = ∑ a ∈ L, if t < w (c a) then 1 else 0 := by
    rw [← sum_filter]
    simp [level]
  change (∑ t ∈ range m.factorial, (level L c w t).card) = _
  simp_rw [hh]
  rw [sum_comm,← weight_sum hm hs c]
  refine sum_congr rfl ?_
  intro a ha
  have he : (range m.factorial).filter (· < w (c a)) = range (w (c a)) := by
    ext t
    rw [mem_filter,mem_range,mem_range]
    exact and_iff_right_of_imp (fun h => h.trans_le (weight_le hm hs ha c))
  rw [← sum_filter,he]
  simp [w]

end VCShadow.Hall
#print axioms VCShadow.Hall.weight_mul
#print axioms VCShadow.Hall.levels_sum
