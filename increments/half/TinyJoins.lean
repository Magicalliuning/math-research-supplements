import JoinWindow
import IntegerArray
import ReliabilityMonotonicity
import Mathlib.Tactic.FinCases

/-! Small fixed-order cores. Only four-color maps and smaller finite
tables are used. Their interpretation comes from the partition formula. -/
namespace OMA.S_half_connected_spanning_subgraphs.PowerTable
open SimpleGraph Finset Stars FairStates Tune Colors Arrays Monotonicity
open scoped Classical
variable {r k : ℕ}

def table (E : Pairs r) (k : ℕ) : ℤ :=
  ∑ c : Fin r → Fin r, ((r-Arrays.length c).factorial:ℤ) *
    ((-1:ℤ)^(Arrays.length c-1) * (Arrays.length c-1).factorial * 2^equalPairs E c *
      (Arrays.load c univ:ℤ)^k)

theorem table_value (a : Fin r) (G : SimpleGraph (Fin r)) (k : ℕ) (E : Pairs r)
    (he : G.edgeSet=(E:Set (Sym2 (Fin r)))) :
    table E k=(r.factorial:ℤ)*connectingCount (full G k) := by
  unfold full table
  rw [formula a,← group_all]
  apply sum_congr rfl
  intro c _
  have hw : Arrays.load c univ=weight (Setoid.ker c) univ := by
    unfold Arrays.load weight
    apply sum_congr rfl
    intro x _
    apply congrArg (fun S : Finset (Fin r) => (2:ℕ)^S.card)
    ext y
    simp only [mem_filter,Setoid.ker_def]
  rw [term,length_eq,equal_pairs G E he,hw,prod_const,card_univ,Fintype.card_fin]

theorem join_edges (G : SimpleGraph (Fin r)) (k : ℕ) :
    2^(full G k).edgeSet.ncard = 2^G.edgeSet.ncard * (2^r)^k := by
  simpa only [card_univ,Fintype.card_fin,prod_const] using
    total G (fun _ : Fin k => (univ : Finset (Fin r)))

theorem table_half (a : Fin r) (G : SimpleGraph (Fin r)) {k : ℕ} (E : Pairs r)
    (he : G.edgeSet=(E:Set (Sym2 (Fin r)))) (hh : IsHalfConnected (full G k)) :
    2*table E k=(r.factorial:ℤ)*(2^E.card*(2^r)^k) := by
  unfold IsHalfConnected at hh
  rw [join_edges,he,Set.ncard_coe_finset] at hh
  rw [table_value a G k E he,mul_left_comm]
  exact congrArg (fun z : ℤ => (r.factorial:ℤ)*z) (by exact_mod_cast hh)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8000 in
lemma four_table : table (∅ : Pairs 4) 4 = 24*36317 := by decide +kernel

theorem four_four (G : SimpleGraph (Fin 4)) : ¬ IsHalfConnected (full G 4) := by
  let B := full (⊥ : SimpleGraph (Fin 4)) 4
  have h := table_value (0:Fin 4) (⊥ : SimpleGraph (Fin 4)) 4 ∅ (by simp)
  rw [four_table,show (4:ℕ).factorial=24 by decide] at h
  have hc : connectingCount B=36317 := by
    change connectingCount (full (⊥ : SimpleGraph (Fin 4)) 4)=36317
    omega
  have ht : 2^B.edgeSet.ncard < 2*connectingCount B := by
    rw [hc,show 2^B.edgeSet.ncard=65536 by
      unfold B
      rw [join_edges,edgeSet_bot,Set.ncard_empty];decide]
    decide
  obtain ⟨T,hl,hT⟩ := Set.nonempty_of_ncard_ne_zero (by omega : connectingCount B≠0)
  have he : B ≤ full G 4 := sup_le_sup (map_monotone _ bot_le) le_rfl
  exact (supergraph_gt_half_not_half (hT.mono hl) ht he).2

def triples (b : Fin 3 → Bool) : Pairs 3 :=
  (if b 0 then {s(0,1)} else ∅) ∪
  (if b 1 then {s(0,2)} else ∅) ∪
  (if b 2 then {s(1,2)} else ∅)

lemma triple_edges (G : SimpleGraph (Fin 3)) :
    ∃ b, G.edgeSet=(triples b : Set (Sym2 (Fin 3))) := by
  let b : Fin 3 → Bool := ![decide (G.Adj 0 1),decide (G.Adj 0 2),decide (G.Adj 1 2)]
  refine ⟨b,?_⟩
  ext e
  induction e using Sym2.inductionOn with
  | _ i j =>
    rw [mem_edgeSet,mem_coe]
    have h10 := G.adj_comm (u:=1) (v:=0)
    have h20 := G.adj_comm (u:=2) (v:=0)
    have h21 := G.adj_comm (u:=2) (v:=1)
    have select (z e : Sym2 (Fin 3)) (a : Bool) :
        z ∈ (if a then {e} else ∅ : Finset (Sym2 (Fin 3))) ↔ a=true ∧ z=e := by
      cases a <;> simp
    simp only [triples,mem_union,select,Sym2.eq_iff]
    fin_cases i <;> fin_cases j <;> simp [b,h10,h20,h21]

def triple_test (b : Fin 3 → Bool) (k : ℕ) :=
  2*table (triples b) k ≠ ((3:ℕ).factorial:ℤ)*(2^(triples b).card*(2^3)^k)

instance (b : Fin 3 → Bool) (k : ℕ) : Decidable (triple_test b k) := by
  unfold triple_test;infer_instance

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8000 in
lemma triple_table : ∀ b : Fin 3 → Bool, triple_test b 3 ∧ triple_test b 4 ∧ triple_test b 5 := by
  decide +kernel

theorem three_more (hk : 3≤k) (G : SimpleGraph (Fin 3)) : ¬ IsHalfConnected (full G k) := by
  intro h
  have hl := ((half _).mp h).symm.le.trans (window G 0 k).2
  have hm : k<6 := by
    by_contra! h6
    have hh := hl.trans (pow_le_pow_of_le_one (keep_ge 3) (keep_le 3) h6)
    norm_num [keep,step] at hh
  obtain ⟨b,hb⟩ := triple_edges G
  have ht := table_half 0 G (triples b) hb h
  obtain ⟨h3,h4,h5⟩ := triple_table b
  have he : k=3 ∨ k=4 ∨ k=5 := by omega
  rcases he with rfl|rfl|rfl
  · exact h3 ht
  · exact h4 ht
  exact h5 ht

#print axioms table_value
#print axioms table_half
#print axioms four_table
#print axioms four_four
#print axioms triple_edges
#print axioms triple_table
#print axioms three_more
end OMA.S_half_connected_spanning_subgraphs.PowerTable
