import ShadowDual

/-!
# Missing traces and signs of expansion coefficients

For an omitted pattern B on E, the coordinate indexed by a d-face T
vanishes exactly when B is not a subset of T. Its other possible signs
only depend on the size of the intersection with E.
-/

namespace VCShadow

open Finset

variable {α : Type*} [DecidableEq α] {d : ℕ} {F : Finset (Finset α)}
variable {T E B : Finset α} {w : α → ℚ} {c : ℚ} {μ : F → ℚ}

structure Missing (d : ℕ) (F : Finset (Finset α)) (E B : Finset α) : Prop where
  size : E.card = d + 1
  sub : B ⊆ E
  absent : ∀ A ∈ F, E ∩ A ≠ B

theorem exists_missing (hvc : F.vcDim ≤ d) (he : E.card = d + 1) :
    ∃ B, Missing d F E B := by
  by_contra h
  have hsh : F.Shatters E := by
    intro B hb
    by_contra hn
    exact h ⟨B, he, hb, fun A ha hea => hn ⟨A, ha, hea⟩⟩
  have := hsh.card_le_vcDim.trans hvc
  omega

theorem Missing.cell_zero (h : Missing d F E B) (μ : F → ℚ) :
    cell μ B (E \ B) = 0 := by
  refine sum_eq_zero ?_
  intro A _
  apply if_neg
  rintro ⟨hs, hd⟩
  apply h.absent A.val A.property
  refine Subset.antisymm ?_ (subset_inter h.sub hs)
  intro i hi
  by_contra hn
  exact disjoint_left.mp hd (mem_sdiff.mpr ⟨(mem_inter.mp hi).1, hn⟩) (mem_inter.mp hi).2

variable [Fintype α]

theorem Dual.missing_zero (h : Dual d F T μ) (hb : Balanced d F w c)
    (hm : Missing d F E B) (hn : ¬ B ⊆ T) : moment μ E = 0 := by
  have hz := hm.cell_zero μ
  rw [h.off_cell hb disjoint_sdiff (by rw [union_sdiff_of_subset hm.sub, hm.size]) hn,
    union_sdiff_of_subset hm.sub] at hz
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

theorem Dual.missing_value (h : Dual d F T μ) (hb : Balanced d F w c)
    (hm : Missing d F E B) (hs : B ⊆ T) :
    cell μ B ((E \ B) ∩ T) = (-1 : ℚ) ^ (d - B.card) * moment μ E := by
  have he := hm.size
  have ht := h.size
  have hbc := card_le_card hs
  have hn : ¬ E ⊆ T := fun het => by have := card_le_card het; omega
  obtain ⟨i, hi⟩ := sdiff_nonempty.mpr hn
  obtain ⟨hie, hit⟩ := mem_sdiff.mp hi
  have hib : i ∉ B := fun hiB => hit (hs hiB)
  let N := (E \ B).erase i
  have hin : i ∉ N := notMem_erase _ _
  have hh : insert i N = E \ B := insert_erase (mem_sdiff.mpr ⟨hie, hib⟩)
  have heq : insert i B ∪ N = E := by
    rw [insert_union, ← union_insert, hh, union_sdiff_of_subset hm.sub]
  have hdis : Disjoint B N :=
    disjoint_of_subset_right (erase_subset _ _) disjoint_sdiff
  have hcard : N.card = d - B.card := by
    have hcn := card_insert_of_notMem hin
    rw [hh, card_sdiff_of_subset hm.sub] at hcn
    omega
  have hlow : (B ∪ N).card ≤ d := by
    rw [card_union_of_disjoint hdis]
    omega
  have he' := hm.cell_zero μ
  rw [← hh, cell_insert, sub_eq_zero] at he'
  rw [← hh, insert_inter_of_notMem hit, ← h.restrict_cell hb hdis hlow, he',
    h.off_cell hb (disjoint_insert_left.mpr ⟨hin, hdis⟩)
      (by rw [heq, he]) (fun hsub => hit (hsub (mem_insert_self _ _))), heq, hcard]

theorem Dual.missing_pos (h : Dual d F T μ) (hb : Balanced d F w c)
    (hm : Missing d F E B) (hs : B ⊆ T) :
    0 < (-1 : ℚ) ^ (d - (E ∩ T).card) * moment μ E := by
  have hdis : Disjoint B ((E \ B) ∩ T) :=
    disjoint_of_subset_right inter_subset_left disjoint_sdiff
  have hsub : B ∪ (E \ B) ∩ T ⊆ T := union_subset hs inter_subset_right
  have hp := h.cell_positive hb hdis hsub
  rw [h.missing_value hb hm hs, ← mul_assoc, ← pow_add] at hp
  have heq : (E \ B) ∩ T = (E ∩ T) \ B := by
    ext i
    simp only [mem_inter, mem_sdiff]
    tauto
  have hcount := card_sdiff_add_card_eq_card (subset_inter hm.sub hs)
  have ht := (card_le_card (show E ∩ T ⊆ T from inter_subset_right)).trans h.size.le
  have hn : ((E \ B) ∩ T).card + (d - B.card) =
      (d - (E ∩ T).card) + 2 * ((E ∩ T).card - B.card) := by
    rw [heq]
    omega
  rw [hn, pow_add, pow_mul] at hp
  simpa using hp

theorem Dual.missing_iff (h : Dual d F T μ) (hb : Balanced d F w c)
    (hm : Missing d F E B) : moment μ E ≠ 0 ↔ B ⊆ T := by
  constructor
  · exact fun hne => by_contra fun hn => hne (h.missing_zero hb hm hn)
  · intro hs he
    have hp := h.missing_pos hb hm hs
    rw [he, mul_zero] at hp
    exact lt_irrefl _ hp

theorem Dual.facet_value (h : Dual d F T μ) (hb : Balanced d F w c)
    (hm : Missing d F E B) (hs : B ⊆ T) (ht : T ⊆ E) :
    (c - ∑ i ∈ B, w i) * moment μ E = c - ∑ i ∈ T, w i := by
  have he : (E \ B) ∩ T = T \ B := by
    ext i
    simp only [mem_inter, mem_sdiff]
    have h1 : i ∈ T → i ∈ E := fun hi => ht hi
    tauto
  have hc := h.cell_full hb (P := B) (N := T \ B) disjoint_sdiff
    (union_sdiff_of_subset hs)
  have hv := h.missing_value hb hm hs
  rw [he] at hv
  rw [hv, card_sdiff_of_subset hs, h.size, mul_left_comm] at hc
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hc

end VCShadow
