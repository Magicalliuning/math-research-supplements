import FailedCut

/-! Retain the random edges at a chosen set of outside vertices. Repeatedly
retain one more such vertex while its degree is affordable. -/
namespace OMA.S_half_connected_spanning_subgraphs.Reserve
open SimpleGraph Finset Cuts FairStates
open scoped Classical
variable {n t : ℕ} {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)} {x y : Fin n}

def pin (T : Finset (Fin n)) (i : Fin n) := if i∈T then i.val+1 else 0

noncomputable def charge (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) :=
  (outer G (pin T)).edgeSet.ncard

lemma unpaid (h : x∉T) (k : y∉T) : pin T x=pin T y := by simp only [pin,if_neg h,if_neg k]

lemma equal_free (hne : x≠y) (h : pin T x=pin T y) : x∉T ∧ y∉T := by
  unfold pin at h
  split at h <;> rename_i hx <;> split at h <;> rename_i hy
  · exact (hne (Fin.ext (by omega))).elim
  · omega
  · omega
  exact ⟨hx,hy⟩

lemma start (G : SimpleGraph (Fin n)) : charge G ∅=0 := by
  have he : outer G (pin ∅)=⊥ := by
    ext i j
    exact ⟨fun e => (e.2 (unpaid (notMem_empty _) (notMem_empty _))).elim,fun e => e.elim⟩
  rw [charge,he,edgeSet_bot,Set.ncard_empty]

lemma one_more (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (x : Fin n) :
    charge G (insert x T) ≤ charge G T+G.degree x := by
  have hs : (outer G (pin (insert x T))).edgeSet ⊆ (outer G (pin T)).edgeSet ∪ G.incidenceSet x := by
    intro e
    induction e using Sym2.inductionOn with
    | _ i j =>
      intro he
      have h := (mem_edgeSet _).mp he
      by_cases hi : i=x
      · subst i;exact Or.inr ((mem_incidenceSet _ _ _).mpr h.1)
      by_cases hj : j=x
      · subst j
        exact Or.inr (by rw [Sym2.eq_swap];exact (mem_incidenceSet _ _ _).mpr h.1.symm)
      refine Or.inl ((mem_edgeSet _).mpr ⟨h.1,fun hh => h.2 ?_⟩)
      simp only [pin,mem_insert,hi,hj,false_or]
      exact hh
  have hd : (G.incidenceSet x).ncard=G.degree x := by
    rw [← G.card_incidenceFinset_eq_degree,← Set.ncard_coe_finset,G.coe_incidenceFinset]
  unfold charge
  rw [← hd]
  exact (Set.ncard_le_ncard hs).trans (Set.ncard_union_le _ _)

def budget (t j : ℕ) := (2*t+2)*2^j

lemma add_budget (t j : ℕ) : budget t (j+1)=2*budget t j := by
  unfold budget;rw [pow_succ];ring

theorem reserve (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (t : ℕ) :
    ∃ T ⊆ S, charge G T+(2*t+2) ≤ budget t S.card ∧
      ∀ x∈S, x∉T → charge G T+(2*t+2) < G.degree x := by
  suffices h : ∀ j : ℕ, ∀ T ⊆ S, S.card ≤ T.card+j →
      charge G T+(2*t+2) ≤ budget t T.card →
      ∃ U ⊆ S, charge G U+(2*t+2) ≤ budget t S.card ∧
        ∀ x∈S, x∉U → charge G U+(2*t+2) < G.degree x from
    h S.card ∅ (empty_subset _) (by simp) (by simp [start,budget])
  intro j
  induction j with
  | zero =>
    intro T ht hs ha
    have he : T=S := eq_of_subset_of_card_le ht (by omega)
    subst T
    exact ⟨S,Subset.refl _,ha,fun _ h hn => (hn h).elim⟩
  | succ j ih =>
    intro T ht hs ha
    by_cases he : ∃ x∈S, x∉T ∧ G.degree x ≤ charge G T+(2*t+2)
    · obtain ⟨x,hx,h0,hd⟩ := he
      apply ih (insert x T) (insert_subset hx ht)
      · rw [card_insert_of_notMem h0];omega
      rw [card_insert_of_notMem h0,add_budget]
      have h := one_more G T x
      omega
    refine ⟨T,ht,ha.trans ?_,fun x hx hn => lt_of_not_ge fun hh => he ⟨x,hx,hn,hh⟩⟩
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2) (card_le_card ht))

#print axioms one_more
#print axioms reserve
end OMA.S_half_connected_spanning_subgraphs.Reserve
