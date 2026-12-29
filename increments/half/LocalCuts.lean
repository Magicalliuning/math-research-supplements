import RiskSum

/-! The earlier bound on the two-color sum needs the independence cap
only on the vertices that are actually being colored. -/
namespace OMA.S_half_connected_spanning_subgraphs.Dom
open SimpleGraph Finset Cuts FairStates
open scoped Classical
variable {n r : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}

def LocalBound (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (r : ℕ) :=
  ∀ I ⊆ S, Stable G I → I.card ≤ r

lemma local_vertex (h : LocalBound G S r) (hs : S.Nonempty) :
    ∃ x ∈ S, (S.card-1)/r ≤ (neighbors G S x).card := by
  obtain ⟨I,hi,hI,hsub⟩ := max_stable G S
  by_contra! hn
  have ht : (I.biUnion (around G S)).card ≤ ∑ x ∈ I, (S.card-1)/r := by
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro i hmem
    rw [around_card]
    exact hn i (hi hmem)
  rw [sum_const,smul_eq_mul] at ht
  have hw := (card_le_card hsub).trans (ht.trans
    ((Nat.mul_le_mul_right _ (h _ hi hI)).trans (Nat.mul_div_le _ _)))
  have hp := card_pos.mpr hs
  omega

theorem local_envelope (S : Finset (Fin n)) (h : LocalBound G S r) :
    Z G S ≤ ∏ i ∈ range S.card, (1+(3/4:ℝ)^(i/r)) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hne
    · simp [Z,between]
    obtain ⟨x,hx,hd⟩ := local_vertex h hne
    let T := S.erase x
    have hn : x ∉ T := notMem_erase _ _
    have hm : insert x T=S := insert_erase hx
    have hc := card_erase_add_one hx
    have hw : T.card=S.card-1 := by unfold T;omega
    have he : neighbors G T x = neighbors G S x := by
      ext y
      simp only [neighbors,T,mem_filter,mem_erase]
      exact ⟨fun hh => ⟨hh.1.2,hh.2⟩,fun hh => ⟨⟨hh.2.ne.symm,hh.1⟩,hh.2⟩⟩
    have hi := insert_estimate G hn
    rw [hm,he] at hi
    apply hi.trans
    rw [← hc,prod_range_succ]
    have hd' : T.card/r ≤ (neighbors G S x).card := by rwa [hw]
    exact mul_le_mul (ih T (erase_ssubset hx) (fun I hi => h I (hi.trans (erase_subset _ _))))
      (add_le_add le_rfl (pow_le_pow_of_le_one (by norm_num) (by norm_num) hd'))
      (by positivity) (prod_nonneg fun _ _ => by positivity)

theorem local_sum (hr : 0<r) (S : Finset (Fin n)) (h : LocalBound G S r) :
    Z G S ≤ (2:ℝ)^(8*r) := by
  have hg : (∑ i ∈ range S.card, (3/4:ℝ)^(i/r)) ≤ 4*r := by
    have hsub := range_mono (Nat.le_mul_of_pos_left S.card hr)
    apply le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity))
    rw [geometric_blocks hr]
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
  exact (local_envelope S h).trans ((Real.prod_one_add_le_exp_sum _ (by intro i;positivity)).trans
    ((Real.exp_le_exp.mpr hg).trans (cap_exp r)))

theorem empty_probability (G : SimpleGraph (Fin n)) {A Y : Finset (Fin n)} (_ha : A ⊆ Y) :
    pr G (emptyCut Y A) = (1/2:ℝ)^between G A (Y \ A) := by
  let V : Finset (Pair n) := A.sigma (neighbors G (Y \ A))
  have hv (z : Pair n) : z ∈ V ↔ z.1∈A ∧ z.2∈Y \ A ∧ G.Adj z.1 z.2 := by
    simp only [V,mem_sigma,neighbors,mem_filter]
  have hi (z : Pair n) (hz : z∈V) (w : Pair n) (hw : w∈V)
      (e : s(z.1,z.2)=s(w.1,w.2)) : z=w := by
    rcases Sym2.eq_iff.mp e with ⟨e1,e2⟩|⟨e1,_⟩
    · exact Sigma.ext e1 (heq_of_eq e2)
    exact ((mem_sdiff.mp ((hv w).mp hw).2.1).2 (e1 ▸ ((hv z).mp hz).1)).elim
  have hh : V.card=between G A (Y \ A) := card_sigma _ _
  rw [← hh,← no_edge V (fun z => z.1) (fun z => z.2) (fun z h => ((hv z).mp h).2.2) hi]
  apply pr_congr
  intro F hf
  refine ⟨fun h z hz => h _ ((hv z).mp hz).1 _ ((hv z).mp hz).2.1,?_⟩
  intro h x hx y hy e
  exact h ⟨x,y⟩ ((hv _).mpr ⟨hx,hy,hf e⟩) e

theorem mean_cuts (h : LocalBound G S r) (hr : 0<r) :
    mean G (fun F => ((cuts F S).card:ℝ)) ≤ 2^(8*r) := by
  have he := mean_events G S.powerset (emptyCut S)
  change mean G (fun F => ((cuts F S).card:ℝ)) = _ at he
  rw [he]
  apply le_trans _ (local_sum hr S h)
  unfold Z
  apply sum_le_sum
  intro A ha
  rw [empty_probability G (mem_powerset.mp ha)]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

#print axioms local_sum
#print axioms empty_probability
#print axioms mean_cuts
end OMA.S_half_connected_spanning_subgraphs.Dom
