import RegionDrop
import StateEdit

/-! Counting the singletons of the quotient by open components. -/
noncomputable section
open SimpleGraph Finset FairCube BitEntropy
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
variable {n : ℕ} {W X R : Edges n} {i j v : Fin n} {S : Set (Fin n)}

lemma cross_regions (W : Edges n) (i j : Fin n) (h : ¬(g W).Reachable i j) :
    ((regions W).filter (fun S => s(i,j) ∈ allcross S)) =
      {side i (g W),side j (g W)} := by
  have hi : i ≠ j := by rintro rfl; exact h (Reachable.refl _)
  ext S
  rw [mem_filter,mem_insert,mem_singleton,cross_iff]
  by_cases hS : S ∈ regions W
  · rw [region_mem (i := i) hS,region_mem (i := j) hS]
    have hne : side i (g W) ≠ side j (g W) := mt region_eq.mp h
    exact ⟨fun hh => by tauto,by
      rintro (rfl|rfl) <;> simp [hi,hne,hne.symm,here]⟩
  exact ⟨fun hh => (hS hh.1).elim,by rintro (rfl|rfl) <;> exact (hS (here _ _)).elim⟩

theorem incident_count (W : Edges n) (e : Sym2 (Fin n)) :
    (((regions W).filter fun S => e ∈ allcross S).card:ℝ) = 2*drop components W e := by
  refine Sym2.inductionOn e ?_
  intro i j
  rw [drop_formula]
  by_cases hr : (g W).Reachable i j
  · have hz : ((regions W).filter fun S => s(i,j) ∈ allcross S) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro S h
      obtain ⟨hs,he⟩ := mem_filter.mp h
      obtain ⟨v,rfl⟩ := from_region hs
      exact (cross_iff.mp he).2 ((side_ok W v).reach hr)
    simp [hr,hz]
  rw [cross_regions W i j hr,if_neg hr,card_insert_of_notMem,card_singleton]
  · norm_num
  · simpa only [mem_singleton] using mt region_eq.mp hr

theorem sum_degrees (R W : Edges n) :
    (∑ S ∈ regions W, ((cut R S).card:ℝ)) = 2*∑ e ∈ R, drop components W e := by
  have h₁ (S) : ((cut R S).card:ℝ) = ∑ e ∈ R, if e ∈ allcross S then (1:ℝ) else 0 := by
    rw [sum_boole]
    congr 2
  simp_rw [h₁]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro e _
  rw [sum_boole,incident_count]

def retained (S : Set (Fin n)) (X : Edges n) := S ∈ regions X

lemma retained_after (hS : S ∈ regions W) (h : W ⊆ X) (he : stable X S) : retained S X := by
  obtain ⟨v,rfl⟩ := from_region hS
  unfold retained
  rw [← fixed_region h he]
  exact here _ _

lemma retained_if_missed (hS : S ∈ regions W) {x : Edges n} (hx : x ⊆ R)
    (hm : Disjoint x (cut R S)) : retained S (W ∪ x) := by
  apply retained_after hS subset_union_left
  apply stable_of_away
  rw [Finset.disjoint_union_left]
  obtain ⟨v,rfl⟩ := from_region hS
  exact ⟨(side_ok _ _).away,Finset.disjoint_left.mpr (fun _ ha hb =>
    Finset.disjoint_left.mp hm ha (mem_inter.mpr ⟨hx ha,hb⟩))⟩

lemma single_retain (hS : S ∈ regions W) (R : Edges n) :
    1/(2:ℝ)^(cut R S).card ≤ avg R W (mark (retained S)) := by
  have hh : cnt R W (fun _ => True) ≤ 2^(cut R S).card * cnt R W (retained S) := by
    apply edits
    intro x hx _
    refine ⟨x \ cut R S,sdiff_subset.trans hx,retained_if_missed hS (sdiff_subset.trans hx)
      (Finset.disjoint_left.mpr (fun _ ha => (mem_sdiff.mp ha).2)),?_⟩
    ext e
    simp
  have h₁ : cnt R W (fun _ => True) = (2:ℝ)^R.card := by
    rw [sum_cells]
    simp [card_powerset]
  rw [h₁] at hh
  rw [avg_mark,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hh]

lemma retained_total (W X : Edges n) :
    (∑ S ∈ regions W, mark (retained S) X) ≤ components X := by
  unfold mark components
  rw [sum_boole]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro S ha
  exact (mem_filter.mp ha).2

theorem expected_isolates (R W : Edges n) :
    (∑ S ∈ regions W, 1/(2:ℝ)^(cut R S).card) ≤ avg R W components := by
  apply le_trans (sum_le_sum (fun S h => single_retain h R))
  unfold avg
  simp only [div_eq_mul_inv]
  rw [← sum_mul,sum_comm]
  exact mul_le_mul_of_nonneg_right (sum_le_sum (fun _ _ => retained_total _ _)) (by positivity)

lemma integer_line {d r : ℕ} : (r:ℝ)+1-d ≤ 2^r*(1/(2:ℝ)^d) := by
  rcases le_or_gt d r with hs|hs
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hs
    have hh : u+1 ≤ 2^u := Nat.lt_two_pow_self
    have ht : (u:ℝ)+1 ≤ (2:ℝ)^u := by exact_mod_cast hh
    rw [Nat.cast_add,pow_add]
    field_simp
    linarith
  have hu : (r:ℝ)+1 ≤ d := by exact_mod_cast hs
  exact le_trans (by linarith : (r:ℝ)+1-d ≤ 0) (by positivity)

theorem sparse_bound (R W : Edges n) (r : ℕ) :
    ((r:ℝ)+1)*components W - 2*∑ e ∈ R, drop components W e ≤
      2^r*avg R W components := by
  have hh := sum_le_sum (s := regions W)
    (fun S _ => integer_line (d := (cut R S).card) (r := r))
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sum_degrees,← mul_sum] at hh
  rw [components,mul_comm ((r:ℝ)+1)]
  exact hh.trans (mul_le_mul_of_nonneg_left (expected_isolates _ _) (by positivity))

theorem region_law (s : Fin n) : Law (components (n := n)) := by
  refine ⟨?_,?_,fun _ _ h e => drop_anti h e,?_⟩
  · intro W
    unfold components
    exact_mod_cast (show 1 ≤ (regions W).card from card_pos.mpr ⟨_,here W s⟩)
  · intro W e
    rcases drop_values W e with h|h <;> rw [h] <;> norm_num
  intro R W
  have h := sparse_bound R W 12
  norm_num at h
  by_cases hu : 6*components W ≤ ∑ e ∈ R, drop components W e
  · exact Or.inl hu
  exact Or.inr (by linarith only [hu,h])

#print axioms sum_degrees
#print axioms expected_isolates
#print axioms region_law
end OMA.S_half_connected_spanning_subgraphs.CutFlower
