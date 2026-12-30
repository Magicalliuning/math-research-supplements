import CutMass

/-! Delete all edges at the root. Relative to the non-isolation product
the correction term has a controlled loss at each neighbor. -/
namespace OMA.S_half_connected_spanning_subgraphs.Isolation
open SimpleGraph Join Finset Tune Frontier BlockFrontier
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {r i : Fin n}

def High (G : SimpleGraph (Fin n)) := 2^G.edgeSet.ncard ≤ 2*connectingCount G
abbrev rest (r : Fin n) : Finset (Fin n) := univ.erase r
noncomputable def mass (G : SimpleGraph (Fin n)) := ∑ i, step (G.degree i)

lemma root_size (G : SimpleGraph (Fin n)) (r : Fin n) :
    (interior G (rest r)).edgeSet.ncard + G.degree r=G.edgeSet.ncard := by
  have he : (interior G (rest r)).edgeSet=G.edgeSet \ G.incidenceSet r := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mem_edgeSet,Set.mem_sdiff]
      change G.Adj x y ∧ x∈rest r ∧ y∈rest r ↔
        s(x,y)∈G.edgeSet ∧ ¬(s(x,y)∈G.edgeSet ∧ r∈s(x,y))
      simp only [mem_edgeSet,rest,mem_erase,mem_univ,and_true,Sym2.mem_iff]
      grind
  have hd : (G.incidenceSet r).ncard=G.degree r := by
    rw [← G.card_incidenceFinset_eq_degree,← Set.ncard_coe_finset,G.coe_incidenceFinset]
  rw [he,← hd]
  exact Set.ncard_sdiff_add_ncard_of_subset (fun _ h => h.1)

lemma root_neighbor (G : SimpleGraph (Fin n)) (hi : i∈rest r) :
    (interior G (rest r)).neighborFinset i = (G.neighborFinset i).erase r := by
  ext j
  rw [mem_neighborFinset,mem_erase,mem_neighborFinset]
  change G.Adj i j ∧ i∈rest r ∧ j∈rest r ↔ _
  simp only [hi,true_and,rest,mem_erase,mem_univ,and_true]
  tauto

lemma root_step (G : SimpleGraph (Fin n)) (hi : i∈rest r) :
    step ((interior G (rest r)).degree i) =
      if i∈G.neighborFinset r then 2*step (G.degree i) else step (G.degree i) := by
  rw [← card_neighborFinset_eq_degree,root_neighbor G hi,← card_neighborFinset_eq_degree]
  by_cases he : i∈G.neighborFinset r
  · have hm : r∈G.neighborFinset i :=
      (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp he).symm
    have hh := card_erase_add_one hm
    rw [if_pos he,← hh,step_succ]
    ring
  have hm : r∉G.neighborFinset i := fun h =>
    he ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp h).symm)
  rw [if_neg he,erase_eq_of_notMem hm]

theorem root_lower (hn : 2≤n) (hg : High G) (r : Fin n) :
    1/2+step (G.degree r)*load (interior G (rest r)) (rest r) ≤ load G (rest r) := by
  have hu : (rest r).Nonempty := card_pos.mp (by simp [rest];omega)
  have he : 2^G.edgeSet.ncard * step (G.degree r) =
      2^(interior G (rest r)).edgeSet.ncard := by
    rw [step,one_div_pow,← div_eq_mul_one_div,div_eq_iff (by positivity),← pow_add,root_size]
  have h : (2:ℝ)^G.edgeSet.ncard ≤ 2*(connectingCount G:ℝ) := by
    unfold High at hg; exact_mod_cast hg
  have ht := one_root G r
  change (connectingCount G:ℝ)+correction G (rest r) ≤ cap G (rest r) at ht
  rw [correction,if_pos hu,cap,cap] at ht
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<2^G.edgeSet.ncard by positivity)
  rw [mul_add,← mul_assoc,he]
  linarith only [ht,h]

lemma base_product (hn : 2≤n) (hg : High G) (r : Fin n) :
    1/2 ≤ load G (rest r) := by
  have h := root_lower hn hg r
  exact (le_add_of_nonneg_right (mul_nonneg (step_pos _).le (load_nn _ _))).trans h

lemma small_vertex (hn : 3≤n) (hg : High G) (hi : i∈rest r) : step (G.degree i) ≤ 1/4 := by
  have h1 : 2 ≤ (rest r).card := by simp [rest];omega
  have h2 : 0 < ((rest r).erase i).card := by rw [card_erase_of_mem hi];omega
  obtain ⟨j,hj⟩ := card_pos.mp h2
  have hp := base_product (by omega) hg r
  change 1/2 ≤ ∏ x ∈ rest r, keep (G.degree x) at hp
  rw [← prod_erase_mul _ _ hi,← prod_erase_mul _ _ hj] at hp
  have ht : (∏ x ∈ ((rest r).erase i).erase j,keep (G.degree x)) ≤ 1 :=
    prod_le_one (fun _ _ => keep_ge _) (fun _ _ => keep_le _)
  have hu := hp.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ht (keep_ge _)) (keep_ge _))
  rw [one_mul] at hu
  have hd : 2≤G.degree i := by
    by_contra! h
    have hx : keep (G.degree i) ≤ 1/2 := by
      have := step_mono (show G.degree i≤1 by omega)
      rw [show step 1=1/2 by norm_num [step]] at this
      unfold keep;linarith
    have hv := mul_le_mul_of_nonneg_left hx (keep_ge (G.degree j))
    have hw : keep (G.degree j)<1 := sub_lt_self _ (step_pos _)
    linarith
  exact (step_mono hd).trans (by norm_num [step])

theorem high_mass (hn : 3≤n) (hg : High G) : mass G ≤ 3/4 :=
  mass_from_products hn (fun i => G.degree i) (base_product (by omega) hg)

#print axioms root_size
#print axioms root_step
#print axioms root_lower
#print axioms small_vertex
#print axioms high_mass
end OMA.S_half_connected_spanning_subgraphs.Isolation
