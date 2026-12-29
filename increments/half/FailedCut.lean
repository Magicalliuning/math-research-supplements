import FreeWires

/-! The cost of a failed cut and a discrete gap for every nontrivial
partition in a half-connected graph. -/
namespace OMA.S_half_connected_spanning_subgraphs.Cuts
open SimpleGraph Finset FairStates Join Bundle
open scoped Classical
variable {n : ℕ} {G F : SimpleGraph (Fin n)} {x y : Fin n}

abbrev Pair (n : ℕ) := Σ _ : Fin n, Fin n

noncomputable def crossing (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) : Finset (Pair n) :=
  X.sigma (neighbors G (univ \ X))

lemma pair_mem {X : Finset (Fin n)} {z : Pair n} :
    z ∈ crossing G X ↔ z.1 ∈ X ∧ z.2 ∉ X ∧ G.Adj z.1 z.2 := by
  simp only [crossing,mem_sigma,neighbors,mem_filter,mem_sdiff,mem_univ,true_and]

lemma pair_size (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) :
    (crossing G X).card = width G X := by
  rw [crossing,card_sigma]
  rfl

def missed (X : Finset (Fin n)) (F : SimpleGraph (Fin n)) :=
  ∀ x ∈ X, ∀ y ∉ X, ¬ F.Adj x y

theorem missed_prob (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) :
    pr G (missed X) = (1/2:ℝ)^width G X := by
  have hi (z : Pair n) (hz : z ∈ crossing G X) (w : Pair n) (hw : w ∈ crossing G X)
      (e : s(z.1,z.2)=s(w.1,w.2)) : z=w := by
    rcases Sym2.eq_iff.mp e with ⟨e1,e2⟩|⟨e1,_⟩
    · exact Sigma.ext e1 (heq_of_eq e2)
    exact ((pair_mem.mp hw).2.1 (e1 ▸ (pair_mem.mp hz).1)).elim
  rw [← pair_size,← no_edge (crossing G X) (fun z => z.1) (fun z => z.2)
      (fun _ h => (pair_mem.mp h).2.2) hi]
  apply pr_congr
  intro F hf
  refine ⟨fun h z hz => h _ (pair_mem.mp hz).1 _ (pair_mem.mp hz).2.1,?_⟩
  intro h x hx y hy e
  exact h ⟨x,y⟩ (pair_mem.mpr ⟨hx,hy,hf e⟩) e

theorem connected_of_half (hg : IsHalfConnected G) : G.Connected := by
  have h : 0 < 2 * connectingCount G := hg.symm ▸ Nat.two_pow_pos _
  have hp : 0 < connectingCount G := Nat.pos_of_mul_pos_left h
  obtain ⟨F,hf,hc⟩ := (Set.ncard_pos (Set.toFinite _)).mp hp
  exact hc.mono hf

lemma dyadic_gap {m z : ℕ} (h : (1/2:ℝ) < (z:ℝ)/2^m) :
    1/2 + 1/2^(m+1) ≤ (z:ℝ)/2^m := by
  rw [div_lt_div_iff₀ (by norm_num) (by positivity),one_mul] at h
  have hn : 2^m+1 ≤ z*2 := Nat.succ_le_of_lt (by exact_mod_cast h)
  have hh : (2:ℝ)^m+1 ≤ z*2 := by exact_mod_cast hn
  rw [pow_succ]
  field_simp
  linarith

theorem repair_gap (hg : IsHalfConnected G) (c : Fin n → ℕ)
    (hne : x ≠ y) (he : c x=c y) :
    1/2 + 1/2^((outer G c).edgeSet.ncard+1) ≤ pr G (repaired c) := by
  have hw := strict (connected_of_half hg) c hne he
  rw [(half G).mp hg, outer_probability] at hw
  rw [outer_probability]
  exact dyadic_gap hw

def splits (c : Fin n → ℕ) (X : Finset (Fin n)) :=
  ∃ i ∈ X, ∃ j ∉ X, c i=c j

lemma splits_missed (c : Fin n → ℕ) (h : repaired c F) (hn : ¬F.Connected) :
    ∃ X : Finset (Fin n), splits c X ∧ missed X F := by
  have hh : ∃ i j, c i=c j ∧ ¬ F.Reachable i j := by
    by_contra! he
    exact hn (transfer_conn h fun i j e =>
      e.elim (fun q => q.reachable) (fun q => he i j q.2))
  obtain ⟨i,j,hij,hno⟩ := hh
  let X := univ.filter (F.Reachable i)
  refine ⟨X,⟨i,mem_filter.mpr ⟨mem_univ _,Reachable.refl _⟩,
    j,fun hh => hno (mem_filter.mp hh).2,hij⟩,?_⟩
  exact fun u hu v hv e => hv (mem_filter.mpr
    ⟨mem_univ _,(mem_filter.mp hu).2.trans e.reachable⟩)

#print axioms missed_prob
#print axioms connected_of_half
#print axioms repair_gap
#print axioms splits_missed
end OMA.S_half_connected_spanning_subgraphs.Cuts
