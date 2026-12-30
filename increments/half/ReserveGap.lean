import ReserveEdges
import DyadicTune

/-! Removing a bounded set from consideration cannot leave an arbitrarily
reliable common component in a half graph. The vertices need to be joined
in the original random state. Paths may use the vertices set aside. -/
namespace OMA.S_half_connected_spanning_subgraphs.Reserve
open SimpleGraph Finset Cuts FairStates Tune Bundle
open scoped Classical
variable {n : ℕ} {G F : SimpleGraph (Fin n)} {S T : Finset (Fin n)} {x y : Fin n}

def apart (S : Finset (Fin n)) (F : SimpleGraph (Fin n)) :=
  ∃ x∉S, ∃ y∉S, ¬ F.Reachable x y

def misses (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (i : Fin n)
    (F : SimpleGraph (Fin n)) :=
  ∀ j∈G.neighborFinset i \ S, ¬F.Adj i j

def lack (G : SimpleGraph (Fin n)) (S T : Finset (Fin n)) (F : SimpleGraph (Fin n)) :=
  ∃ i∈S \ T, misses G S i F

lemma missing_one (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (i : Fin n) :
    pr G (misses G S i) = step (G.neighborFinset i \ S).card := by
  apply no_edge _ (fun _ => i) id
  · exact fun _ h => (mem_neighborFinset _ _ _).mp (mem_sdiff.mp h).1
  intro a ha b _ he
  rcases Sym2.eq_iff.mp he with h|h
  · exact h.2
  exact (((mem_neighborFinset _ _ _).mp (mem_sdiff.mp ha).1).ne h.2.symm).elim

lemma too_few (h : ∀ i∈S, i∉T → charge G T+(2*S.card+2)<G.degree i) :
    pr G (lack G S T) ≤ step (charge G T+2) := by
  have hs (i : Fin n) (hi : i∈S \ T) :
      pr G (misses G S i) ≤ step (charge G T+2+S.card) := by
    rw [missing_one]
    apply step_mono
    have hl := h i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2
    have he : G.neighborFinset i ⊆ (G.neighborFinset i \ S) ∪ S := by
      intro j hj
      by_cases hh : j∈S
      · exact mem_union.mpr (Or.inr hh)
      exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hj,hh⟩))
    have hc := (card_le_card he).trans (card_union_le _ _)
    rw [card_neighborFinset_eq_degree] at hc
    omega
  refine (union_bound _ _ (misses G S)).trans ((sum_le_sum hs).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have ht : ((S \ T).card:ℝ)≤2^S.card := by
    exact_mod_cast (card_le_card (sdiff_subset (s:=S) (t:=T))).trans
      (Nat.lt_two_pow_self (n:=S.card)).le
  refine (mul_le_mul_of_nonneg_right ht (step_pos _).le).trans_eq ?_
  unfold step
  rw [pow_add,one_div_pow,one_div_pow]
  field_simp

lemma recover (h : repaired (pin T) F) (ha : ¬apart S F) (hn : ¬lack G S T F) :
    F.Connected := by
  have enter (i : Fin n) (hi : i∉T) : ∃ j∉S, F.Reachable i j := by
    by_cases hs : i∈S
    · have he : ¬misses G S i F := fun he => hn ⟨i,mem_sdiff.mpr ⟨hs,hi⟩,he⟩
      unfold misses at he
      push Not at he
      obtain ⟨j,hj,e⟩ := he
      exact ⟨j,(mem_sdiff.mp hj).2,e.reachable⟩
    exact ⟨i,hs,.refl _⟩
  refine transfer_conn h ?_
  intro i j he
  rcases he with he|he
  · exact he.reachable
  obtain ⟨hi,hj⟩ := equal_free he.1 he.2
  obtain ⟨a,hs,h1⟩ := enter i hi
  obtain ⟨b,ht,h2⟩ := enter j hj
  have hm : F.Reachable a b := Classical.byContradiction fun hr => ha ⟨a,hs,b,ht,hr⟩
  exact h1.trans (hm.trans h2.symm)

theorem separation (hg : IsHalfConnected G) (hx : x∉S) (hy : y∉S) (hne : x≠y) :
    step (budget S.card S.card) ≤ pr G (apart S) := by
  obtain ⟨T,ht,hb,hh⟩ := reserve G S S.card
  have hw := repair_gap hg (pin T) hne (unpaid (fun h => hx (ht h)) (fun h => hy (ht h)))
  have h1 : pr G (repaired (pin T)) ≤ rel G + (pr G (apart S) + step (charge G T+2)) := by
    refine le_trans ?_ ((FairStates.union G SimpleGraph.Connected
      (fun F => apart S F ∨ lack G S T F)).trans (add_le_add le_rfl
        ((FairStates.union _ _ _).trans (add_le_add le_rfl (too_few hh)))))
    apply pr_mono
    intro F _ h
    by_cases ha : apart S F
    · exact Or.inr (Or.inl ha)
    by_cases hl : lack G S T F
    · exact Or.inr (Or.inr hl)
    exact Or.inl (recover h ha hl)
  rw [(half G).mp hg] at h1
  have h2 : 1/2 + step (charge G T+1) ≤ pr G (repaired (pin T)) := by
    rw [step,one_div_pow]
    exact hw
  refine (step_mono (show charge G T+2 ≤ budget S.card S.card by omega)).trans ?_
  rw [show charge G T+2=charge G T+1+1 by omega,step_succ] at h1 ⊢
  linarith

#print axioms too_few
#print axioms recover
#print axioms separation
end OMA.S_half_connected_spanning_subgraphs.Reserve
