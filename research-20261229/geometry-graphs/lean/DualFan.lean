import FanIdentity

/-! The two endpoint charges can be summed when the edge is absent. -/
noncomputable section
open SimpleGraph Finset BitEntropy FairCube
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
variable {n : ℕ} {F Y : Edges n} {u v : Fin n}

def rate (F : Edges n) (u : Fin n) := ((2:ℝ)^(cut F {u}).card-1)⁻¹

lemma fan_sub (F : Edges n) (u v : Fin n) (Y : Edges n) :
    fan F u v Y ⊆ cut F {u} :=
  fun _ he => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp he).1).1,(mem_inter.mp he).2⟩

lemma full_fan (hn : u ≠ v) (hy : Y ⊆ F) (he : s(u,v) ∉ F)
    (hc : (fan F u v Y).card = (cut F {u}).card) :
    fan F v u Y = ∅ := by
  have heq := eq_of_subset_of_card_le (fan_sub F u v Y) hc.ge
  have hd : Disjoint Y (allcross {u}) := by
    refine Finset.disjoint_left.mpr ?_
    intro e hy' he'
    have h : e ∈ fan F u v Y := heq.symm ▸
      (show e ∈ cut F {u} from mem_inter.mpr ⟨hy hy',he'⟩)
    exact Finset.disjoint_left.mp (side_ok Y v).away hy' (mem_inter.mp (mem_inter.mp h).1).2
  have hs : side u (g Y) = {u} := by
    ext w
    exact ⟨fun h => ((stable_of_away hd).reach h).mp (Set.mem_singleton u),
      fun h => (Set.mem_singleton_iff.mp h).symm ▸ side_self _ _⟩
  rw [fan,hs]
  apply eq_empty_iff_forall_notMem.mpr
  intro e
  refine Sym2.inductionOn e ?_
  intro i j hm
  obtain ⟨hh,hv⟩ := mem_inter.mp hm
  obtain ⟨hf,hu⟩ := mem_inter.mp hh
  have ha : i=u ∨ j=u := by
    by_contra! h
    exact (cross_iff.mp hu).2 (by simp [h.1,h.2])
  have hb : i=v ∨ j=v := by
    by_contra! h
    exact (cross_iff.mp hv).2 (by simp [h.1,h.2])
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact hn rfl
  · exact he hf
  · exact he (by rwa [Sym2.eq_swap])
  · exact hn rfl

lemma score_le (k d : ℕ) (h : k ≤ d) :
    ((2:ℝ)^d-1)⁻¹ * (2^k-1) ≤ 1 := by
  by_cases hd : d=0
  · simp [hd]
  have hp : (0:ℝ) < 2^d-1 :=
    sub_pos.mpr (one_lt_pow₀ (by norm_num) hd)
  rw [inv_mul_le_iff₀ hp,mul_one]
  linarith only [pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h]

lemma score_small (k d : ℕ) (h : k < d) :
    ((2:ℝ)^d-1)⁻¹ * (2^k-1) ≤ 1/2 := by
  have hp : (0:ℝ) < 2^d-1 :=
    sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
  rw [inv_mul_le_iff₀ hp]
  have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show k+1 ≤ d from h)
  rw [pow_succ] at hh
  linarith only [hh]

lemma sep_swap (u v : Fin n) (Y : Edges n) : sep v u Y ↔ sep u v Y :=
  ⟨fun h => ⟨fun i => (h.1 i).symm,fun e => h.2 e.symm⟩,
   fun h => ⟨fun i => (h.1 i).symm,fun e => h.2 e.symm⟩⟩

lemma scores (hne : u ≠ v) (hy : Y ⊆ F) (he : s(u,v) ∉ F) :
    rate F u * fanCharge F u v Y + rate F v * fanCharge F v u Y ≤
      if sep u v Y then (1:ℝ) else 0 := by
  rw [fanCharge,fanCharge,sep_swap u v Y]
  by_cases hs : sep u v Y
  · rw [if_pos hs,if_pos hs,if_pos hs]
    unfold rate
    have hu := card_le_card (fan_sub F u v Y)
    have hv := card_le_card (fan_sub F v u Y)
    rcases hu.eq_or_lt with h|h
    · rw [full_fan hne hy he h,card_empty,pow_zero,sub_self,mul_zero,add_zero]
      exact score_le _ _ hu
    rcases hv.eq_or_lt with h'|h'
    · have he' : s(v,u) ∉ F := by rwa [Sym2.eq_swap]
      rw [full_fan hne.symm hy he' h',card_empty,pow_zero,sub_self,mul_zero,zero_add]
      exact score_le _ _ hv
    linarith only [score_small _ _ h,score_small _ _ h']
  · simp [hs]

theorem nonedge_ratio (hne : u ≠ v) (he : s(u,v) ∉ F) :
    (rate F u + rate F v) * cnt F ∅ success ≤ cnt F ∅ (sep u v) := by
  rw [add_mul]
  calc
    _ = rate F u * (∑ Y ∈ F.powerset, fanCharge F u v Y) +
        rate F v * (∑ Y ∈ F.powerset, fanCharge F v u Y) := by
          rw [← fan_identity F hne,← fan_identity F hne.symm]
    _ ≤ _ := by
      rw [mul_sum,mul_sum,← sum_add_distrib,sum_cells]
      apply sum_le_sum
      intro Y hy
      rw [empty_union]
      exact scores hne (mem_powerset.mp hy) he

#print axioms nonedge_ratio
end OMA.S_half_connected_spanning_subgraphs.CutFlower
