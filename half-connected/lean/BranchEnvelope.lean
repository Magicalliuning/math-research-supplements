import BranchCounts
import EntropyRound

/-! Entropy after arbitrary fixed-open bits and the strict bound
on a minimal network whose source has two different neighbours. -/
noncomputable section
open SimpleGraph Finset BitEntropy Real
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
open Join
variable {n r : ℕ} {W R X : Edges n} {s t i j v w : Fin n} {u : ℝ}

lemma free_positive (hc : joins (W ∪ R)) (hx : W ⊆ X) (ht : two s (g X)) :
    1 ≤ (cut R (side s (g X))).card := by
  let S := side s (g X)
  by_contra! h
  change (cut R S).card < 1 at h
  have hn : cut R S = ∅ := card_eq_zero.mp (by omega)
  have hs : stable (W ∪ R) S := by
    apply stable_of_away
    rw [Finset.disjoint_union_left]
    exact ⟨(stable_of_subset (side_ok X s) hx).away,Finset.disjoint_iff_inter_eq_empty.mpr hn⟩
  obtain ⟨hnc,v,hv⟩ := ht
  unfold joins at hc
  exact hnc (finish_touch hv ((hs.reach (hc s v)).mp (side_self _ _)))

lemma residual_cost (hc : joins (W ∪ R)) (hw : width W R s t r) (hx : W ⊆ X) :
    theta r * (if sep s t X then 1 else 0) +
    log 2 * (if together s t X then 1 else 0) ≤
      ∑ S, theta (R ∩ allcross S).card *
        (if bond s S (g X) then 1 else 0) := by
  apply le_trans _ (single_le_sum (f := fun S => theta (R ∩ allcross S).card *
      (if bond s S (g X) then 1 else 0))
    (fun S _ => mul_nonneg (theta_nonneg _) (by split <;> norm_num))
    (mem_univ (side s (g X))))
  by_cases hs : sep s t X
  · have he : ¬together s t X := fun h => hs.2 h.2
    have hd : bond s (side s (g X)) (g X) := ⟨⟨fun h => hs.2 (h s t),t,hs.1⟩,rfl⟩
    rw [if_pos hs,if_neg he,if_pos hd,mul_one,mul_one,mul_zero,add_zero]
    exact increasing (hw _ ⟨side_self _ _,hs.2,stable_of_subset (side_ok X s) hx⟩)
  rw [if_neg hs,mul_zero,zero_add]
  by_cases he : together s t X
  · have hd : bond s (side s (g X)) (g X) := ⟨he.1,rfl⟩
    rw [if_pos he,if_pos hd,mul_one,mul_one]
    simpa only [theta_one,cut] using increasing (free_positive hc hx he.1)
  rw [if_neg he,mul_zero]
  exact mul_nonneg (theta_nonneg _) (by split <;> norm_num)

theorem residual_entropy (hc : joins (W ∪ R)) (hw : width W R s t r) (hd : Disjoint W R) :
    theta r * cnt R W (sep s t) + log 2 * cnt R W (together s t) ≤
      potential R.card (cnt R W joins) := by
  apply le_trans _ (entropy (cut_rules s) R W hd)
  simp_rw [sum_cells,mul_sum]
  rw [← sum_add_distrib,sum_comm (s := univ (α := Set (Fin n)))]
  exact sum_le_sum fun _ _ => residual_cost hc hw subset_union_left

lemma cnt_positive (hc : joins (W ∪ R)) : 0 < cnt R W joins := by
  have h : 0 < (cells R W joins).card :=
    card_pos.mpr ⟨R,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hc⟩⟩
  unfold cnt
  exact_mod_cast h

theorem branch_envelope (hc : joins (W ∪ R)) (hw : width W R s t r)
    (he : essential W R s t r) (hd : Disjoint W R) (hr : 2 ≤ r)
    (hn : ¬(g W).Reachable s t) (hf : Fork W R s i v j w) (u : ℝ) :
    ∃ k, cnt R W (sep s t) + u * cnt R W joins <
      (2:ℝ)^R.card * line (2^r-1) u k := by
  have h₁ := residual_entropy hc hw hd
  have h₂ := branch_count hw he (by omega) hn hf
  have h₃ := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hr
  apply rounded (Z := cnt R W (together s t)) (by norm_num at h₃; linarith)
    (cnt_nonneg _ _ _) (cnt_positive hc) (by positivity)
  · rwa [sub_add_cancel]
  rw [sub_add_cancel,log_pow 2 R.card]
  exact h₁

#print axioms residual_entropy
#print axioms branch_envelope
end OMA.S_half_connected_spanning_subgraphs.CutFlower
