import StateEdit

/-! Collapse an entire block at once when every nonempty opening
has the same effect. -/
noncomputable section
open Finset
open scoped Classical
namespace BitEntropy
variable {E : Type*} [DecidableEq E] {R W D : Finset E} {A : Finset E → Prop}

theorem by_block (hd : D ⊆ R) (W : Finset E) (A : Finset E → Prop) :
    cnt R W A = ∑ y ∈ D.powerset, cnt (R \ D) (W ∪ y) A := by
  let f := fun z : Finset E × Finset E => if A (W ∪ z.1 ∪ z.2) then (1:ℝ) else 0
  have he : (∑ y ∈ D.powerset, cnt (R \ D) (W ∪ y) A) =
      ∑ z ∈ D.powerset ×ˢ (R \ D).powerset, f z := by
    rw [sum_product]
    simp_rw [sum_cells]
    rfl
  rw [he,sum_cells]
  refine sum_bij' (fun x _ => (x ∩ D,x \ D)) (fun z _ => z.1 ∪ z.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp hx) (Subset.refl _))⟩
  · rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    exact mem_powerset.mpr (union_subset ((mem_powerset.mp hx).trans hd)
      ((mem_powerset.mp hy).trans sdiff_subset))
  · intro x _
    rw [union_comm,sdiff_union_inter]
  · rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    have h₁ : x ⊆ D := mem_powerset.mp hx
    have h₂ : y ⊆ R \ D := mem_powerset.mp hy
    apply Prod.ext <;> ext a <;> simp only [mem_inter,mem_sdiff,mem_union]
    · exact ⟨fun h => h.1.resolve_right (fun ha => (mem_sdiff.mp (h₂ ha)).2 h.2),
        fun h => ⟨Or.inl h,h₁ h⟩⟩
    · exact ⟨fun h => h.1.resolve_left (fun ha => h.2 (h₁ ha)),
        fun h => ⟨Or.inr h,(mem_sdiff.mp (h₂ h)).2⟩⟩
  · intro x _
    unfold f
    rw [union_assoc W,union_comm (x ∩ D),sdiff_union_inter]

theorem collapse (hd : D ⊆ R) (h : ∀ y ⊆ D, y.Nonempty →
    cnt (R \ D) (W ∪ y) A = cnt (R \ D) (W ∪ D) A) :
    cnt R W A = cnt (R \ D) W A + (2^D.card-1)*cnt (R \ D) (W ∪ D) A := by
  have hm : ∅ ∈ D.powerset := by simp
  rw [by_block hd,← add_sum_erase _ _ hm,union_empty]
  congr 1
  calc
    _ = ∑ _y ∈ D.powerset.erase ∅, cnt (R \ D) (W ∪ D) A := by
      apply sum_congr rfl
      intro y hy
      obtain ⟨hn,hy⟩ := mem_erase.mp hy
      exact h y (mem_powerset.mp hy) (nonempty_iff_ne_empty.mpr hn)
    _ = _ := by
      rw [sum_const,card_erase_of_mem hm,card_powerset,nsmul_eq_mul,
        Nat.cast_sub (one_le_pow₀ (by decide)),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]

lemma cnt_congr {V : Finset E} {B : Finset E → Prop}
    (h : ∀ x ⊆ R, A (W ∪ x) ↔ B (V ∪ x)) :
    cnt R W A = cnt R V B := by
  rw [sum_cells,sum_cells]
  exact sum_congr rfl fun x hx => if_congr (h x (mem_powerset.mp hx)) rfl rfl

#print axioms collapse
end BitEntropy
