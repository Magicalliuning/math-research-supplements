import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Nat.Log

/-! Binary codes whose word weights are all divisible by three.

A generator matrix is specified by the set of message positions used by each output
coordinate. Repeated sets are repeated columns. The empty column always outputs zero.
The inverse transform below recovers every nonempty column multiplicity modulo three
from the residue weights of the codewords.
-/
namespace Erdos564DivisibleCode
open Finset
open scoped BigOperators

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- Walsh character over the field with three elements. -/
def character (a : Finset I) (x : I → ZMod 2) : ZMod 3 := ∏ i ∈ a, (-1) ^ (x i).val

private theorem character_mul (a b : Finset I) (x : I → ZMod 2) :
    character a x * character b x = ∏ i : I, (if i ∈ a then (-1 : ZMod 3) ^ (x i).val else 1) *
      (if i ∈ b then (-1 : ZMod 3) ^ (x i).val else 1) := by
  rw [prod_mul_distrib]
  simp [character]

private theorem orthogonal (a b : Finset I) :
    (∑ x : I → ZMod 2, character a x * character b x) =
      if a=b then (2 : ZMod 3)^(Fintype.card I) else 0 := by
  classical
  simp_rw [character_mul]
  rw [← Fintype.prod_sum (fun (i : I) (t : ZMod 2) => (if i ∈ a then (-1 : ZMod 3) ^ t.val else 1) *
      (if i ∈ b then (-1 : ZMod 3)^t.val else 1))]
  have h (i : I) : (∑ t : ZMod 2, (if i ∈ a then (-1 : ZMod 3)^t.val else 1) *
      (if i ∈ b then (-1 : ZMod 3)^t.val else 1)) = if (i ∈ a ↔ i ∈ b) then 2 else 0 := by
    by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;> simp only [ha,hb,if_true,if_false] <;> decide
  simp_rw [h]
  by_cases hh : a=b
  · simp [hh]
  · rw [if_neg hh]
    obtain ⟨i,hi⟩ : ∃ i, ¬ (i ∈ a ↔ i ∈ b) := by
      by_contra! h; exact hh (ext h)
    exact prod_eq_zero (mem_univ i) (if_neg hi)

omit [Fintype I] in
private theorem character_sign (a : Finset I) (x : I → ZMod 2) :
    character a x = 1 ∨ character a x = -1 := by
  classical
  induction a using Finset.induction_on with
  | empty => simp [character]
  | insert i a hi ih =>
    have h (t : ZMod 2) : (-1 : ZMod 3)^t.val = 1 ∨ (-1 : ZMod 3)^t.val = -1 := by
      fin_cases t <;> decide
    rw [character, prod_insert hi]
    unfold character at ih
    rcases h (x i) with h | h <;> rcases ih with ih | ih <;> rw [h,ih] <;> decide

/-- The Hamming weight of the encoded word at `x`, reduced modulo three. -/
def residue (col : J → Finset I) (x : I → ZMod 2) : ZMod 3 :=
  ∑ j, if character (col j) x = 1 then 0 else 1

omit [Fintype I] in
private theorem scaled_bit (a : Finset I) (x : I → ZMod 2) :
    (2 : ZMod 3) * (if character a x = 1 then 0 else 1) = 1 - character a x := by
  rcases character_sign a x with h | h <;> rw [h] <;> decide

/-- Inverse Walsh transform for every nonzero column type. -/
theorem recover_multiplicity (col : J → Finset I) {a : Finset I} (ha : a ≠ ∅) :
    (∑ x : I → ZMod 2, (2 * residue col x) * character a x) =
      -((2 : ZMod 3)^(Fintype.card I) * ((univ.filter (fun j => col j = a)).card : ℕ)) := by
  have h0 : (∑ x : I → ZMod 2, character a x) = 0 := by
    simpa [character, Ne.symm ha] using orthogonal (∅ : Finset I) a
  simp only [residue, mul_sum, scaled_bit, sum_mul]
  rw [sum_comm]
  simp only [sub_mul, one_mul, sum_sub_distrib, h0, zero_sub, orthogonal]
  rw [sum_neg_distrib, neg_inj, natCast_card_filter, mul_sum]
  apply sum_congr rfl
  intro j _
  split_ifs <;> simp

theorem multiplicity_zero_of_all_weights_zero (col : J → Finset I)
    (h : ∀ x, residue col x = 0) {a : Finset I} (ha : a ≠ ∅) :
    (((univ.filter (fun j => col j = a)).card : ℕ) : ZMod 3) = 0 := by
  have hw := recover_multiplicity col ha
  simp only [h, mul_zero, zero_mul, sum_const_zero, zero_eq_neg] at hw
  exact (mul_eq_zero.mp hw).resolve_left (pow_ne_zero _ (by decide : (2 : ZMod 3) ≠ 0))

/-- A binary linear code is three-divisible exactly when each nonzero generator
column occurs with multiplicity divisible by three. No restriction on zero columns. -/
theorem all_weights_zero_iff (col : J → Finset I) :
    (∀ x, residue col x = 0) ↔ ∀ a : Finset I, a ≠ ∅ → 3 ∣ (univ.filter (fun j => col j = a)).card := by
  constructor
  · intro h a ha
    exact (ZMod.natCast_eq_zero_iff _ _).mp (multiplicity_zero_of_all_weights_zero col h ha)
  · intro h x
    let f := fun a : Finset I => if character a x = 1 then (0 : ZMod 3) else 1
    have hsum := sum_fiberwise_eq_sum_filter' (univ : Finset J) (univ : Finset (Finset I)) col f
    simp only [mem_univ, filter_true] at hsum
    change (∑ j, f (col j)) = 0
    rw [← hsum]
    apply sum_eq_zero; intro a _
    by_cases ha : a=∅
    · simp [ha,f,character]
    · rw [sum_const, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ _).mpr (h a ha), zero_mul]

/-- Dimension cost: an injective binary encoder with three-divisible weights
needs at least three output coordinates per input bit. -/
theorem three_mul_dimension_le (col : J → Finset I)
    (inj : Function.Injective (fun x : I → ZMod 2 => fun j => character (col j) x ≠ 1))
    (h : ∀ x, residue col x = 0) : 3 * Fintype.card I ≤ Fintype.card J := by
  classical
  let types := (univ.image col).erase ∅
  let record := fun (x : I → ZMod 2) (t : ↥types) => decide (character t.val x ≠ 1)
  have hrecord : Function.Injective record := by
    intro x y hxy
    apply inj; funext j
    by_cases hj : col j = ∅
    · simp [hj,character]
    · have hjt : col j ∈ types := mem_erase.mpr ⟨hj, mem_image_of_mem _ (mem_univ j)⟩
      apply propext
      simpa only [record, decide_eq_decide] using congrFun hxy ⟨col j,hjt⟩
  have hdim : Fintype.card I ≤ types.card := by
    have hc := Fintype.card_le_of_injective record hrecord
    have hp : 2^(Fintype.card I) ≤ 2^types.card := by simpa [ZMod.card] using hc
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hp
  have lower (t : Finset I) (ht : t ∈ types) : 3 ≤ (univ.filter (fun j => col j = t)).card := by
    have hh := mem_erase.mp ht
    have hd := (all_weights_zero_iff col).mp h t hh.1
    obtain ⟨j,_,hj⟩ := mem_image.mp hh.2
    exact Nat.le_of_dvd (card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩) hd
  calc
    3 * Fintype.card I ≤ 3 * types.card := Nat.mul_le_mul_left _ hdim
    _ = ∑ _t ∈ types, 3 := by simp [Nat.mul_comm]
    _ ≤ ∑ t ∈ types, (univ.filter (fun j => col j = t)).card := sum_le_sum lower
    _ = (univ.filter (fun j => col j ∈ types)).card := sum_card_fiberwise_eq_card_filter _ _ _
    _ ≤ Fintype.card J := card_le_univ _

end Erdos564DivisibleCode
