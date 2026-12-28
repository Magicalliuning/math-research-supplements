import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Critical four-dimensional compression for quadratic lenses, d=m+1, n=m+2.
The eigenvalues l are zero-indexed, with the two outer endpoints at 0 and m+2.
This proves all numerical hypotheses of the Fan--Pall step, including m=2. -/
open Finset
namespace QuadraticLens

structure Spectrum (m : ℕ) (l : ℕ → ℝ) (p : ℝ) : Prop where
  dim : 2 ≤ m
  ordered : ∀ i j, i ≤ j → j ≤ m+2 → l i ≤ l j
  low : l 0 = 0
  high : l (m+2) = 1
  trace : ∑ i ∈ Icc 1 (m+1), l i = ((m : ℝ)+3)*p-1
  split : ∃ j ∈ Icc 1 (m+1), l j = 1-p
  half : p ≤ 1/2

variable {m : ℕ} {l : ℕ → ℝ} {p : ℝ}

lemma Spectrum.pos (h : Spectrum m l p) (i : ℕ) (hi : i ≤ m+2) : 0 ≤ l i :=
  h.low ▸ h.ordered 0 i (Nat.zero_le _) hi

lemma Spectrum.small (h : Spectrum m l p) : l 1 + l 2 ≤ 2*p := by
  have hm := h.dim
  let S := Icc 1 (m+1)
  have h1 : 1 ∈ S := mem_Icc.mpr ⟨le_rfl,by omega⟩
  have e : (S.erase 1).card = m := by
    rw [card_erase_of_mem h1]; unfold S; rw [Nat.card_Icc]; omega
  have hs := card_nsmul_le_sum (S.erase 1) l (l 2) fun i hi => by
    obtain ⟨hne,hj⟩ := mem_erase.mp hi
    obtain ⟨ha,hb⟩ := mem_Icc.mp hj
    exact h.ordered _ _ (by omega) (by omega)
  rw [e,nsmul_eq_mul] at hs
  have ht := add_sum_erase S l h1
  rw [show ∑ i ∈ S, l i = _ from h.trace] at ht
  have hd : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hh := h.ordered 1 2 (by decide) (by omega)
  apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ)+1 by positivity)
  linarith only [h.half,hs,ht,mul_nonneg (show (0:ℝ) ≤ m-1 by linarith) (sub_nonneg.mpr hh)]

lemma Spectrum.large (h : Spectrum m l p) : 2*p ≤ l m + l (m+1) := by
  have hm := h.dim
  obtain ⟨j,hj,hp⟩ := h.split
  obtain ⟨hl,hu⟩ := mem_Icc.mp hj
  let S := Icc 1 (m+1)
  have e : (S.erase j).card = m := by
    rw [card_erase_of_mem hj, Nat.card_Icc]; omega
  let v := if j=m+1 then l m else l (m+1)
  have hv : v + (1-p) ≤ l m + l (m+1) := by
    unfold v
    rw [← hp]
    split
    · subst j; exact le_rfl
    · linarith [h.ordered j m (by omega) (by omega)]
  have hs := sum_le_card_nsmul (S.erase j) l v fun i hi => by
    obtain ⟨hne,hi⟩ := mem_erase.mp hi
    obtain ⟨_,hi⟩ := mem_Icc.mp hi
    unfold v
    split
    · exact h.ordered _ _ (by omega) (by omega)
    · exact h.ordered _ _ (by omega) (by omega)
  rw [e,nsmul_eq_mul] at hs
  have ht := add_sum_erase S l hj
  rw [show ∑ i ∈ S, l i = _ from h.trace, hp] at ht
  have hd : (2:ℝ) ≤ m := by exact_mod_cast hm
  apply le_trans _ hv
  apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ) by linarith)
  linarith only [hs,ht,mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ 1-2*p by linarith [h.half])]

lemma Spectrum.fourth (h : Spectrum m l p) : l 3 ≤ 2*p := by
  have hm := h.dim
  rcases eq_or_lt_of_le hm with hm₂|hm₃
  · subst m
    obtain ⟨j,hj,hp⟩ := h.split
    have hs := sum_nonneg (s := (Icc 1 (2+1)).erase j) (f := l) fun i hi => by
      obtain ⟨_,hi⟩ := mem_erase.mp hi
      exact h.pos i (by have := (mem_Icc.mp hi).2; omega)
    have ht := add_sum_erase _ l hj
    rw [h.trace,hp] at ht
    norm_num at ht
    by_cases e : j=3
    · subst j; linarith
    have he : 3 ∈ (Icc 1 (2+1)).erase j :=
      mem_erase.mpr ⟨Ne.symm e,mem_Icc.mpr ⟨by decide,by decide⟩⟩
    have hx := single_le_sum (f := l) (fun i hi => h.pos i (by
      have := (mem_Icc.mp (mem_erase.mp hi).2).2; omega)) he
    linarith [h.half]
  have ht : Icc 3 (m+1) ⊆ Icc 1 (m+1) := by
    intro i hi
    have := mem_Icc.mp hi
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hs := sum_le_sum_of_subset_of_nonneg (f := l) ht fun i hi _ =>
    h.pos i (by have := (mem_Icc.mp hi).2; omega)
  rw [h.trace] at hs
  have hlow := card_nsmul_le_sum (Icc 3 (m+1)) l (l 3) fun i hi => by
    have ht' := mem_Icc.mp hi
    exact h.ordered _ _ ht'.1 (by omega)
  rw [Nat.card_Icc,show m+1+1-3 = m-1 by omega,nsmul_eq_mul,
    Nat.cast_sub (by omega),Nat.cast_one] at hlow
  have hd : (3:ℝ) ≤ m := by exact_mod_cast hm₃
  have hp : 0 ≤ p := by linarith [h.small,h.pos 1 (by omega),h.pos 2 (by omega)]
  apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ)-1 by linarith)
  linarith only [hlow,hs,h.half,mul_nonneg (sub_nonneg.mpr hd) hp]

/-- Interlacing for the four target eigenvalues 0, q, 2p-q, 2p. -/
theorem interlace (h : Spectrum m l p) :
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 2*p-q ∧ 2*p-q ≤ 2*p ∧
      (l 0 ≤ 0 ∧ 0 ≤ l (m-1)) ∧
      (l 1 ≤ q ∧ q ≤ l m) ∧
      (l 2 ≤ 2*p-q ∧ 2*p-q ≤ l (m+1)) ∧
      (l 3 ≤ 2*p ∧ 2*p ≤ l (m+2)) := by
  have hm := h.dim
  have h₁ := h.ordered 1 2 (by omega) (by omega)
  have h₂ := h.ordered 2 m hm (by omega)
  have h₃ := h.ordered m (m+1) (by omega) (by omega)
  have hs := h.small
  have hl := h.large
  let q := max (l 1) (2*p-l (m+1))
  have ha : l 1 ≤ q := le_max_left _ _
  have hb : 2*p-l (m+1) ≤ q := le_max_right _ _
  have hc : q ≤ p := max_le (by linarith) (by linarith)
  have hd : q ≤ l m := max_le (by linarith) (by linarith)
  have he : q ≤ 2*p-l 2 := max_le (by linarith) (by linarith)
  have hq := (h.pos 1 (by omega)).trans ha
  exact ⟨q,hq,by linarith,by linarith,⟨h.low.le,h.pos _ (by omega)⟩,⟨ha,hd⟩,
    ⟨by linarith,by linarith⟩,⟨h.fourth,by linarith [h.high,h.half]⟩⟩

#print axioms interlace
end QuadraticLens
