import CubePivotal
import BitEntropy

/-! Condition on the first revealed bit, with an arbitrary fixed open prefix.
No probability theory axioms are required: counts are cast to the reals. -/
noncomputable section
open Finset
open scoped Classical
namespace BitEntropy
variable {E ι : Type*} [DecidableEq E] [Fintype ι] {A : Finset E → Prop}
  {D : ι → Finset E} {B : ι → Finset E → Prop} {R W : Finset E} {e : E}

omit [Fintype ι] in
private lemma payments (L : Finset ι) (b : ι → ℝ) (j : ι → ℕ) (x y : ℝ)
    (hb : ∀ i, 0 ≤ b i) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : ∑ i ∈ L, b i ≤ y-x)
    (h : ∀ i ∈ L, 0 < b i → x+y ≤ ((2:ℝ)^(j i+1)-1)*(y-x)) :
    ∑ i ∈ L, (theta (j i+1) - theta (j i))*b i ≤ gain x y := by
  by_cases hxy : 0 < y-x
  · apply le_of_mul_le_mul_left _ hxy
    rw [mul_sum]
    calc
      _ ≤ ∑ i ∈ L, gain x y*b i := by
        apply sum_le_sum
        intro i hi
        rcases (hb i).eq_or_lt with hz|hp
        · simp [← hz]
        rw [← mul_assoc,mul_comm (y-x)]
        exact mul_le_mul_of_nonneg_right (allocate (j i) hx hy (h i hi hp)) hp.le
      _ ≤ _ := by
        rw [← mul_sum,mul_comm (y-x)]
        exact mul_le_mul_of_nonneg_left hs (gain_pos hx hy)
  · have hz (i) (hi : i ∈ L) : b i = 0 := by
      have he := single_le_sum (f := b) (fun k _ => hb k) hi
      exact le_antisymm (he.trans (hs.trans (not_lt.mp hxy))) (hb i)
    exact le_trans (le_of_eq (sum_eq_zero (fun i hi => by rw [hz i hi,mul_zero]))) (gain_pos hx hy)

private theorem pay_one (h : Rules A D B) (he : e ∉ R) (hR : Disjoint W R) :
    ∑ i with e ∈ D i, (theta ((R ∩ D i).card+1) - theta (R ∩ D i).card) * cnt R W (B i)
      ≤ gain (cnt R W A) (cnt R (insert e W) A) := by
  apply payments _ _ _ _ _ (fun i => cnt_nonneg _ _ _) (cnt_nonneg _ _ _) (cnt_nonneg _ _ _)
  · rw [delta h.mono]
    exact pivotal_total h R W e
  intro i hi hp
  have hpos : 0 < (cells R W (B i)).card := by unfold cnt at hp; exact_mod_cast hp
  obtain ⟨x,hx⟩ := card_pos.mp hpos
  have hw := away h (mem_filter.mp hx).2
  rw [← cnt_split W he,delta h.mono]
  exact controller h (mem_filter.mp hi).2 he (hw.mono_left subset_union_left) hR

theorem entropy (h : Rules A D B) (R W : Finset E) (hR : Disjoint W R) :
    ∑ i, theta (R ∩ D i).card * cnt R W (B i) ≤ potential R.card (cnt R W A) := by
  induction R using Finset.induction_on generalizing W with
  | empty =>
    have he : cnt ∅ W A = if A W then 1 else 0 := by
      rw [sum_cells, powerset_empty, sum_singleton, union_empty]
    rw [he]
    split <;> simp [potential]
  | @insert e R he ih =>
    rw [Finset.disjoint_insert_right] at hR
    have hl := ih W hR.2
    have hr := ih (insert e W) (Finset.disjoint_insert_left.mpr ⟨he,hR.2⟩)
    have hh := add_le_add (add_le_add hl hr) (pay_one h he hR.2)
    rw [card_insert_of_notMem he,cnt_split W he A,split]
    apply le_trans _ hh
    rw [sum_filter,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [cnt_split W he]
    by_cases hi : e ∈ D i
    · rw [if_pos hi,insert_inter_of_mem hi,card_insert_of_notMem (by simp [he]),
          no_open h hi]
      exact le_of_eq (by ring)
    · rw [if_neg hi,insert_inter_of_notMem hi]
      exact le_of_eq (by ring)

#print axioms entropy
end BitEntropy
