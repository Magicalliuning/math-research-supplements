import RiskSum

/-! Split potential neighbors into blocks. Low sampled degree forces
at least one block to miss all its incident edges. -/
namespace OMA.S_half_connected_spanning_subgraphs.Dom
open SimpleGraph Finset Cuts Retain FairStates
open scoped Classical
variable {n L : ℕ} {G : SimpleGraph (Fin n)} {X : Finset (Fin n)}

theorem few_neighbors (G : SimpleGraph (Fin n)) (v : Fin n) (s j : ℕ)
    (W : Finset (Fin n)) (h : W ⊆ G.neighborFinset v) (hw : j*s ≤ W.card) :
    pr G (fun F => (neighbors F W v).card < j) ≤ (j:ℝ)*(1/2:ℝ)^s := by
  induction j generalizing W with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul] at hw
    obtain ⟨B,hB,hb⟩ := exists_subset_card_eq (show s ≤ W.card by omega)
    let V := W \ B
    have hs : j*s ≤ V.card := by have := card_sdiff_add_card_eq_card hB;unfold V;omega
    let P := fun F : SimpleGraph (Fin n) => ∀ x ∈ B, ¬F.Adj v x
    let Q := fun F : SimpleGraph (Fin n) => (neighbors F V v).card < j
    have hp : pr G P = (1/2:ℝ)^s := by
      rw [← hb]
      apply no_edge B (fun _ => v) id
      · exact fun i hi => (mem_neighborFinset _ _ _).mp (h (hB hi))
      intro i hi y _ e
      rcases Sym2.eq_iff.mp e with hh|hh
      · exact hh.2
      exact (((mem_neighborFinset _ _ _).mp (h (hB hi))).ne.symm hh.2).elim
    have hq : pr G Q ≤ (j:ℝ)*(1/2:ℝ)^s := ih V (sdiff_subset.trans h) hs
    have he : pr G (fun F => (neighbors F W v).card < j+1) ≤ pr G (fun F => P F ∨ Q F) := by
      apply pr_mono
      intro F _ hh
      by_cases h0 : P F
      · exact .inl h0
      unfold P at h0
      push Not at h0
      obtain ⟨x,hx,hvx⟩ := h0
      have hlt : (neighbors F V v).card < (neighbors F W v).card := by
        apply card_lt_card
        refine ⟨fun y hy => mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hy).1).1,
          (mem_filter.mp hy).2⟩,?_⟩
        intro hu
        have hm : x ∈ neighbors F V v := hu (mem_filter.mpr ⟨hB hx,hvx⟩)
        exact (mem_sdiff.mp (mem_filter.mp hm).1).2 hx
      exact .inr (show (neighbors F V v).card < j by omega)
    have hu := he.trans (FairStates.union G P Q)
    rw [Nat.cast_add_one]
    linarith only [hp,hq,hu]

def cutoff (L : ℕ) := (L*L)*(L*(L*L))

theorem low_one (G : SimpleGraph (Fin n)) (v : Fin n) (h : cutoff L ≤ G.degree v) :
    (L:ℝ) * pr G (fun F => F.degree v < L*L) ≤ 1 := by
  let j := L*L
  let s := L*j
  have ht := few_neighbors G v s j (G.neighborFinset v) (Subset.refl _)
    (by rw [card_neighborFinset_eq_degree];exact h)
  have hp : pr G (fun F => F.degree v < j) ≤ (j:ℝ)*(1/2:ℝ)^s := by
    apply le_trans _ ht
    apply pr_mono
    intro F _ hf
    have hv : neighbors F (G.neighborFinset v) v ⊆ F.neighborFinset v :=
      fun _ hn => (mem_neighborFinset _ _ _).mpr (mem_filter.mp hn).2
    exact lt_of_le_of_lt ((card_le_card hv).trans_eq (card_neighborFinset_eq_degree _ _)) hf
  apply (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg L)).trans
  rw [← mul_assoc,← Nat.cast_mul,one_div_pow,mul_one_div,div_le_one (by positivity)]
  exact_mod_cast (Nat.lt_two_pow_self (n:=s)).le

theorem mean_low (G : SimpleGraph (Fin n)) (h : ∀ v ∈ X, cutoff L ≤ G.degree v) :
    (L:ℝ) * mean G (fun F => ((low F X (L*L)).card:ℝ)) ≤ (X.card:ℝ) := by
  have hh := mean_events G X (fun v F => F.degree v < L*L)
  have hm : mean G (fun F => ((low F X (L*L)).card:ℝ)) =
      ∑ i ∈ X, pr G (fun F => F.degree i < L*L) := by
    refine Eq.trans ?_ hh
    apply congrArg (mean G)
    funext F
    apply congrArg (fun s : Finset (Fin n) => (s.card:ℝ))
    ext i
    simp only [low,mem_filter]
  rw [hm,mul_sum]
  have he := sum_le_sum (s:=X) (fun x hx => low_one G x (h x hx))
  simpa only [sum_const,nsmul_eq_mul,mul_one] using he

#print axioms few_neighbors
#print axioms low_one
#print axioms mean_low
end OMA.S_half_connected_spanning_subgraphs.Dom
