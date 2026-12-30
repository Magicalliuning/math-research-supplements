import RootLoss

namespace OMA.S_half_connected_spanning_subgraphs.Isolation
open SimpleGraph Finset Tune Frontier
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {r i : Fin n}

noncomputable def localLoss (G : SimpleGraph (Fin n)) (r i : Fin n) :=
  if i∈G.neighborFinset r then (4/3:ℝ)*step (G.degree i) else 0

noncomputable def totalLoss (G : SimpleGraph (Fin n)) (r : Fin n) :=
  ∑ i ∈ rest r, localLoss G r i

lemma nonneg (G : SimpleGraph (Fin n)) (r i : Fin n) : 0 ≤ localLoss G r i := by
  unfold localLoss
  have := step_pos (G.degree i)
  split <;> positivity

lemma le_third (hn : 3≤n) (hg : High G) (hi : i∈rest r) : localLoss G r i ≤ 1/3 := by
  have hx := small_vertex hn hg hi
  unfold localLoss
  split <;> linarith

lemma local_estimate (hn : 3≤n) (hg : High G) (hi : i∈rest r) :
    keep (G.degree i)*(1-localLoss G r i) ≤ keep ((interior G (rest r)).degree i) := by
  have hx := small_vertex hn hg hi
  have h0 := step_pos (G.degree i)
  unfold keep localLoss
  rw [root_step G hi]
  split
  · nlinarith only [mul_nonneg h0.le (sub_nonneg.mpr hx)]
  simp

lemma combine (hn : 3≤n) (hg : High G) (r : Fin n) :
    load G (rest r)*(∏ i∈rest r, (1-localLoss G r i)) ≤ load (interior G (rest r)) (rest r) := by
  unfold load
  rw [← prod_mul_distrib]
  refine prod_le_prod (fun i hi => mul_nonneg (keep_ge _) (sub_nonneg.mpr ?_))
    (fun _ hi => local_estimate hn hg hi)
  exact (le_third hn hg hi).trans (by norm_num)

lemma one_sub (U : Finset (Fin n)) (f : Fin n → ℝ)
    (hn : ∀ i∈U, 0≤f i) (hu : ∀ i∈U, f i≤1) :
    1-(∑ i∈U,f i) ≤ ∏ i∈U, (1-f i) := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i U hi ih =>
    have h0 := hn i (mem_insert_self _ _)
    have h1 := hu i (mem_insert_self _ _)
    have hx : ∀ j ∈ U, 0≤f j := fun j hj => hn j (mem_insert_of_mem hj)
    have hh := ih hx (fun j hj => hu j (mem_insert_of_mem hj))
    rw [sum_insert hi,prod_insert hi]
    exact le_trans (by linarith only [mul_nonneg h0 (sum_nonneg hx)])
      (mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr h1))

lemma correction_factor (hn : 3≤n) (hg : High G) (r : Fin n) :
    (1/2:ℝ) ≤ load G (rest r)*
      (1-step (G.degree r)+step (G.degree r)*totalLoss G r) := by
  have hh := one_sub (rest r) (localLoss G r) (fun i _ => nonneg G r i)
    (fun _ hi => (le_third hn hg hi).trans (by norm_num))
  have hc := (mul_le_mul_of_nonneg_left hh (load_nn G (rest r))).trans (combine hn hg r)
  change load G (rest r)*(1-totalLoss G r) ≤ _ at hc
  linarith only [root_lower (by omega) hg r,mul_le_mul_of_nonneg_left hc (step_pos (G.degree r)).le]

lemma internal_count (G : SimpleGraph (Fin n)) (r : Fin n) :
    (rest r).filter (fun i => i ∈ G.neighborFinset r)=G.neighborFinset r := by
  ext i
  exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr
    ⟨mem_erase.mpr ⟨((mem_neighborFinset _ _ _).mp h).ne.symm,mem_univ _⟩,h⟩⟩

lemma plain_factor (hn : 3≤n) (hg : High G) (r : Fin n) :
    (1/2:ℝ) ≤ load G (rest r)*(1-step (G.degree r)*(2/3)^G.degree r) := by
  have ht : ((2/3:ℝ)^G.degree r) ≤ (∏ i∈rest r, (1-localLoss G r i)) := by
    have he : ((2/3:ℝ)^G.degree r) = ∏ i∈rest r, if i∈G.neighborFinset r then (2/3:ℝ) else 1 := by
      rw [← prod_filter,internal_count,prod_const,card_neighborFinset_eq_degree]
    rw [he]
    refine prod_le_prod (fun _ _ => by split <;> norm_num) ?_
    intro i hi
    have h := le_third hn hg hi
    split
    · linarith
    rename_i hh
    rw [localLoss,if_neg hh,sub_zero]
  have hc := (mul_le_mul_of_nonneg_left ht (load_nn G (rest r))).trans (combine hn hg r)
  linarith only [root_lower (by omega) hg r,mul_le_mul_of_nonneg_left hc (step_pos (G.degree r)).le]

#print axioms combine
#print axioms correction_factor
#print axioms plain_factor
end OMA.S_half_connected_spanning_subgraphs.Isolation
