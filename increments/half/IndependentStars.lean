import CliqueEstimate

/-! Exact non-isolation count on an independent row. -/
namespace OMA.S_half_connected_spanning_subgraphs.FairStates
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)}

def Live (G : SimpleGraph (Fin n)) (v : Fin n) (F : SimpleGraph (Fin n)) :=
  ∃ w, G.Adj v w ∧ F.Adj v w

lemma live_dep (G : SimpleGraph (Fin n)) (v : Fin n) :
    Depends (G.incidenceSet v) (Live G v) := by
  intro F K he
  exact exists_congr fun w => and_congr_right fun h => he v w ((mem_incidenceSet _ _ _).mpr h)

lemma prob_live (G : SimpleGraph (Fin n)) (v : Fin n) :
    pr G (Live G v) = 1-(1/2:ℝ)^(G.degree v) := by
  have hn : (fun F => ¬Live G v F) = (fun F : SimpleGraph (Fin n) =>
      ∀ i ∈ G.neighborFinset v, ¬F.Adj v i) := by
    funext F
    simp [Live]
  have he : pr G (fun F => ¬ Live G v F) = (1/2:ℝ)^(G.degree v) := by
    rw [hn,← card_neighborFinset_eq_degree]
    apply no_edge (G:=G) _ (fun _ => v) id
    · exact fun i h => (mem_neighborFinset _ _ _).mp h
    intro i hi j _ eq
    exact (Sym2.eq_iff.mp eq).elim (fun h => h.2)
      (fun h => ((mem_neighborFinset _ _ _).mp hi).ne.symm h.2 |>.elim)
  rw [compl] at he;linarith

lemma disjoint_star {u v : Fin n} (hn : u ≠ v) (he : ¬ G.Adj u v) :
    Disjoint (G.incidenceSet u) (G.incidenceSet v) := by
  apply Set.disjoint_left.mpr
  intro e
  refine Sym2.inductionOn e ?_
  intro i j hu hv
  have ea : u=i ∨ u=j := Sym2.mem_iff.mp hu.2
  have eb : v=i ∨ v=j := Sym2.mem_iff.mp hv.2
  have hij := (mem_edgeSet G).mp hu.1
  rcases ea with rfl|rfl <;> rcases eb with rfl|rfl
  · exact hn rfl
  · exact he hij
  · exact he hij.symm
  · exact hn rfl

theorem independent_row {k : ℕ} (u : Fin k → Fin n) (hi : Function.Injective u)
    (he : ∀ i j, ¬G.Adj (u i) (u j)) :
    pr G (fun F => ∀ i, Live G (u i) F) =
      ∏ i, (1 - (1/2:ℝ)^(G.degree (u i))) := by
  have hp := all_prob G Finset.univ (fun i => Live G (u i)) (fun i => G.incidenceSet (u i))
    (fun _ _ => live_dep G _) (fun i _ j _ hn => disjoint_star (hi.ne hn) (he i j))
  simpa only [Finset.mem_univ,forall_const,prob_live] using hp

lemma live_of_connected {F : SimpleGraph (Fin n)} (hle : F ≤ G) (hc : F.Connected)
    {v w : Fin n} (hne : v ≠ w) : Live G v F := by
  obtain ⟨p⟩ := hc v w
  cases p with
  | nil => exact (hne rfl).elim
  | cons e _ => exact ⟨_,hle e,e⟩

#print axioms independent_row
end OMA.S_half_connected_spanning_subgraphs.FairStates
