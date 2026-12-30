import CubePivotal

/-! If the outcome can be changed by editing only a designated set
of free bits, record their original values to get an injection. -/
noncomputable section
open Finset
open scoped Classical
namespace BitEntropy
variable {E : Type*} [DecidableEq E] {R W D : Finset E} {A B P Q : Finset E → Prop}

lemma edits (h : ∀ x ⊆ R, A (W ∪ x) → ∃ y ⊆ R, B (W ∪ y) ∧ x \ D = y \ D) :
    cnt R W A ≤ 2^D.card * cnt R W B := by
  have h₁ (x) (hx : x ∈ cells R W A) :
      ∃ y ∈ cells R W B, x \ D = y \ D := by
    obtain ⟨hs,ha⟩ := mem_filter.mp hx
    obtain ⟨y,hy,hb,hd⟩ := h x (mem_powerset.mp hs) ha
    exact ⟨y,mem_filter.mpr ⟨mem_powerset.mpr hy,hb⟩,hd⟩
  choose! f hf using h₁
  have hc : (cells R W A).card ≤ (D.powerset ×ˢ cells R W B).card := by
    apply card_le_card_of_injOn (fun x => (x ∩ D,f x))
    · intro x hx
      exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,(hf x hx).1⟩
    · intro x hx y hy heq
      have h₂ : x ∩ D = y ∩ D := congrArg Prod.fst heq
      have h₃ : f x = f y := congrArg Prod.snd heq
      have h₄ := (hf x hx).2
      rw [h₃,← (hf y hy).2] at h₄
      exact (sdiff_union_inter x D).symm.trans
        ((congrArg₂ (· ∪ ·) h₄ h₂).trans (sdiff_union_inter y D))
  rw [card_product,card_powerset] at hc
  unfold cnt
  exact_mod_cast hc

lemma subadd (h : ∀ x ⊆ R, A (W ∪ x) → P (W ∪ x) ∨ Q (W ∪ x)) :
    cnt R W A ≤ cnt R W P + cnt R W Q := by
  have hs : cells R W A ⊆ cells R W P ∪ cells R W Q := by
    intro x hx
    obtain ⟨hx,ha⟩ := mem_filter.mp hx
    exact mem_union.mpr ((h x (mem_powerset.mp hx) ha).imp
      (fun hp => mem_filter.mpr ⟨hx,hp⟩) (fun hq => mem_filter.mpr ⟨hx,hq⟩))
  unfold cnt
  exact_mod_cast (card_le_card hs).trans (card_union_le _ _)

lemma cnt_zero (h : ∀ x ⊆ R, ¬A (W ∪ x)) : cnt R W A = 0 := by
  rw [sum_cells]
  exact sum_eq_zero fun x hx => if_neg (h x (mem_powerset.mp hx))

lemma cnt_le (R W : Finset E) (A : Finset E → Prop) :
    cnt R W A ≤ (2:ℝ)^R.card := by
  have h := card_le_card (show cells R W A ⊆ R.powerset from filter_subset _ _)
  rw [card_powerset] at h
  unfold cnt
  exact_mod_cast h

#print axioms edits
end BitEntropy
