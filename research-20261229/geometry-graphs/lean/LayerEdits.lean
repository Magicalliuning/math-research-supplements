import DimensionFree

/-! Low levels are rare in a quotient of bounded average degree.
Edit a single block and iterate the resulting distributional inequality. -/
noncomputable section
open SimpleGraph Finset FairCube BitEntropy
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
variable {n : ℕ} {R W X : Edges n} {S : Set (Fin n)}

lemma add_cost (X Y : Edges n) : components X ≤ components (X ∪ Y) + Y.card := by
  induction Y using Finset.induction_on with
  | empty => simp
  | @insert e Y he ih =>
    have h : drop components (X ∪ Y) e ≤ 1 := by
      rcases drop_values (X ∪ Y) e with h|h <;> norm_num [h]
    rw [drop] at h
    rw [union_insert,card_insert_of_notMem he,Nat.cast_add,Nat.cast_one]
    linarith only [ih,h]

def blocksAt (S : Set (Fin n)) (t : ℝ) (X : Edges n) :=
  retained S X ∧ components X ≤ t

lemma edit_one (hS : S ∈ regions W) (R : Edges n) (t : ℝ) (r : ℕ)
    (hs : (cut R S).card ≤ r) :
    1/(2:ℝ)^(cut R S).card * avg R W (level components t) ≤
      avg R W (mark (blocksAt S (t+r))) := by
  have hh : cnt R W (fun X => components X ≤ t) ≤
      2^(cut R S).card * cnt R W (blocksAt S (t+r)) := by
    apply edits
    intro x hx ht
    refine ⟨x \ cut R S,sdiff_subset.trans hx,⟨retained_if_missed hS (sdiff_subset.trans hx)
      (Finset.disjoint_left.mpr (fun _ ha => (mem_sdiff.mp ha).2)),?_⟩,?_⟩
    · have h := add_cost (W ∪ (x \ cut R S)) (x ∩ cut R S)
      rw [union_assoc,sdiff_union_inter] at h
      exact h.trans (add_le_add ht (Nat.cast_le.mpr ((card_le_card inter_subset_right).trans hs)))
    ext e
    simp
  rw [level,avg_mark,avg_mark]
  field_simp
  linarith only [hh]

lemma weighted_edit (hS : S ∈ regions W) (R : Edges n) (t : ℝ) (r : ℕ) :
    ((r:ℝ)+1-(cut R S).card) * avg R W (level components t) ≤
      2^r * avg R W (mark (blocksAt S (t+r))) := by
  by_cases hs : (cut R S).card ≤ r
  · have ha : 0 ≤ avg R W (level components t) := by
      apply lower
      intro x _
      unfold level mark
      split <;> norm_num
    have hg := mul_le_mul_of_nonneg_right
      (integer_line (d := (cut R S).card) (r := r)) ha
    rw [mul_assoc] at hg
    exact hg.trans (mul_le_mul_of_nonneg_left (edit_one hS R t r hs) (by positivity))
  have hu : (r:ℝ)+1 ≤ (cut R S).card := by exact_mod_cast Nat.lt_of_not_ge hs
  have hn (A : Edges n → Prop) : 0 ≤ avg R W (mark A) := by
    apply lower
    intro x _
    unfold mark
    split <;> norm_num
  exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu)
    (hn (fun X => components X ≤ t))).trans (mul_nonneg (by positivity) (hn _))

lemma all_blocks (W X : Edges n) (t : ℝ) :
    (∑ S ∈ regions W, mark (blocksAt S t) X) ≤ t * level components t X := by
  by_cases h : components X ≤ t
  · simp only [blocksAt,mark,h,and_true,level,if_true,mul_one]
    exact (retained_total W X).trans h
  simp [blocksAt,mark,h,level]

theorem low_count (W R : Edges n) (t : ℝ) (r : ℕ) :
    (((r:ℝ)+1)*components W-2*∑ e ∈ R, drop components W e) *
        avg R W (level components t) ≤
      2^r * ((t+r)*avg R W (level components (t+r))) := by
  have hh := sum_le_sum (fun S hs => weighted_edit hs R t r) (s := regions W)
  rw [← sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,sum_degrees,← mul_sum,
    mul_comm ((regions W).card:ℝ)] at hh
  apply le_trans hh
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← avg_scale]
  unfold avg
  simp only [div_eq_mul_inv]
  rw [← sum_mul,sum_comm]
  exact mul_le_mul_of_nonneg_right (sum_le_sum (fun _ _ => all_blocks _ _ _)) (by positivity)

lemma thin_level (W R : Edges n) (t : ℝ)
    (hl : (∑ e ∈ R, drop components W e) ≤ 8*components W) :
    components W * avg R W (level components t) ≤
      2^16 * ((t+16)*avg R W (level components (t+16))) := by
  have hu := low_count W R t 16
  norm_num at hu ⊢
  have hn : 0 ≤ avg R W (level components t) := by
    apply lower
    intro x _
    unfold level mark
    split <;> norm_num
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [hl]) hn) hu

theorem rare_level (W R : Edges n) {t : ℝ} (ht : 0 ≤ t)
    (hl : (∑ e ∈ R, drop components W e) ≤ 8*components W) :
    components W ^ 2 * avg R W (level components t) ≤ (2^16 * (t+32))^2 := by
  have h₁ := thin_level W R t hl
  have h₂ := thin_level W R (t+16) hl
  have hk : 0 ≤ components W := by unfold components; positivity
  have ha : avg R W (level components (t+16+16)) ≤ 1 := by
    apply upper
    intro x _
    unfold level mark
    split <;> norm_num
  have hi : components W * avg R W (level components (t+16)) ≤ 2^16 * (t+32) := by
    apply h₂.trans
    have hh := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ t+16+16)
    linarith only [hh]
  linarith only [mul_le_mul_of_nonneg_left h₁ hk,
    mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ t+16),ht]

#print axioms low_count
#print axioms rare_level
end OMA.S_half_connected_spanning_subgraphs.CutFlower
