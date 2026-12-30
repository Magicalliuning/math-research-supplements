import JoinWindow
import FreeWires

/-! Collapse a false-twin class together with its common neighborhood
inside the original graph. All edges elsewhere remain independent bits. -/
namespace OMA.S_half_connected_spanning_subgraphs.PowerTable
open SimpleGraph Finset Join Bundle Cuts FairStates Tune
open scoped Classical
variable {r k n : ℕ} {u : Fin r ↪ Fin n} {v : Fin k ↪ Fin n}
variable {G F : SimpleGraph (Fin n)}

def twins (G : SimpleGraph (Fin n)) (u : Fin r ↪ Fin n) (v : Fin k ↪ Fin n) :=
  ∀ i j, G.Adj (v i) j ↔ ∃ a, u a=j

def group (u : Fin r ↪ Fin n) (v : Fin k ↪ Fin n) (x : Fin n) :=
  (∃ a, u a=x) ∨ (∃ i, v i=x)

noncomputable def label (u : Fin r ↪ Fin n) (v : Fin k ↪ Fin n) (x : Fin n) :=
  if group u v x then 0 else x.val+1

def allLive (G : SimpleGraph (Fin n)) (v : Fin k ↪ Fin n) (F : SimpleGraph (Fin n)) :=
  ∀ i, Live G (v i) F

lemma distinct_uv (h : twins G u v) (a : Fin r) (i : Fin k) : u a ≠ v i :=
  fun he => ((h i (v i)).mpr ⟨a,he⟩).ne rfl

lemma common_degree (h : twins G u v) (i : Fin k) : G.degree (v i)=r := by
  have he : G.neighborFinset (v i)=univ.map u := by
    ext x
    simp only [mem_neighborFinset,h i x,mem_map,mem_univ,true_and]
  rw [← card_neighborFinset_eq_degree,he,card_map,card_univ,Fintype.card_fin]

lemma class_law (h : twins G u v) : pr G (allLive G v)=keep r ^ k := by
  have hi (i j) : ¬G.Adj (v i) (v j) := by
    intro he
    obtain ⟨a,ha⟩ := (h i _).mp he
    exact distinct_uv h a j ha
  unfold allLive
  rw [independent_row v v.injective hi]
  simp only [common_degree h,prod_const,card_univ,Fintype.card_fin]
  rfl

lemma live_wire (h : twins G u v) :
    Depends (wire (label u v)).edgeSet (allLive G v) := by
  intro F H he
  refine forall_congr' fun i => ?_
  unfold Live
  refine exists_congr fun j => and_congr_right fun e => he _ _ ?_
  have hi : group u v (v i) := Or.inr ⟨i,rfl⟩
  have hj : group u v j := Or.inl ((h i _).mp e)
  exact (mem_edgeSet _).mpr ⟨e.ne,by rw [label,label,if_pos hi,if_pos hj]⟩

lemma wired_actual (h : twins G u v) (a : Fin r) (hl : allLive G v F)
    (ht : Together u a F) (hw : repaired (label u v) F) : F.Connected := by
  have hs (x : Fin n) (hx : group u v x) : F.Reachable (u a) x := by
    rcases hx with ⟨b,rfl⟩|⟨i,rfl⟩
    · exact ht b
    obtain ⟨j,e,hf⟩ := hl i
    obtain ⟨b,rfl⟩ := (h i j).mp e
    exact (ht b).trans hf.symm.reachable
  apply transfer_conn hw
  intro i j e
  rcases e with e|e
  · exact e.reachable
  have he : label u v i=label u v j := e.2
  unfold label at he
  split at he <;> rename_i hi <;> split at he <;> rename_i hj
  · exact (hs i hi).symm.trans (hs j hj)
  · omega
  · omega
  exact (e.1 (Fin.ext (by omega))).elim

theorem twin_window (h : twins G u v) (a : Fin r) :
    let R := pr G (repaired (label u v))
    R*keep r^k - r*(3/4:ℝ)^k ≤ rel G ∧ rel G ≤ R*keep r^k := by
  let P := repaired (label u v)
  let L := allLive G v
  have hw : pr G (fun F => P F ∧ L F)=pr G P * keep r^k := by
    rw [← class_law h]
    exact independent (repaired_dep _) (live_wire h) disjoint_compl_left
  have hu : rel G ≤ pr G (fun F => P F ∧ L F) := by
    apply pr_mono
    intro F hf hv
    exact ⟨hv.mono le_sup_left,fun i => live_of_connected hf hv (distinct_uv h a i).symm⟩
  have ht := via_common (F:=G) u v (fun i j => ((h j _).mpr ⟨i,rfl⟩).symm) a
  have hs : pr G (fun F => P F ∧ L F) ≤
      pr G (fun F => F.Connected ∨ ¬Together u a F) := by
    apply pr_mono
    intro F _ hf
    by_cases hh : Together u a F
    · exact Or.inl (wired_actual h a hf.2 hh hf.1)
    exact Or.inr hh
  exact ⟨sub_le_iff_le_add.mpr (hw.ge.trans (hs.trans
    ((FairStates.union _ _ _).trans (add_le_add le_rfl ht)))),hu.trans_eq hw⟩

#print axioms common_degree
#print axioms class_law
#print axioms twin_window
end OMA.S_half_connected_spanning_subgraphs.PowerTable
