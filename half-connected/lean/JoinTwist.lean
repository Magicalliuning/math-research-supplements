import JoinCounting

/-! Twisting an attachment preserves both counts in the main problem.
Embeddings may relabel either side, even in the untwisted part. -/
open SimpleGraph
namespace OMA.S_half_connected_spanning_subgraphs.Join

variable {k l n : ℕ} {f f' : Fin k ↪ Fin n} {g g' : Fin l ↪ Fin n}
variable {a b : Fin k} {c d : Fin l} {H : SimpleGraph (Fin k)} {K : SimpleGraph (Fin l)}

lemma wired_flip (H : SimpleGraph (Fin k)) (a b : Fin k) : wired H a b = wired H b a := by
  apply Set.ext
  intro A
  change (A ≤ H ∧ touches A a b) ↔ (A ≤ H ∧ touches A b a)
  exact and_congr_right fun _ => forall_congr' fun _ => or_comm

lemma split_flip (H : SimpleGraph (Fin k)) (a b : Fin k) :
    splitSet H a b = splitSet H b a := by
  apply Set.ext
  intro A
  change (A ∈ wired H a b ∧ ¬A.Reachable a b) ↔ (A ∈ wired H b a ∧ ¬A.Reachable b a)
  rw [wired_flip H a b]
  exact and_congr_right fun _ => not_congr ⟨Reachable.symm, Reachable.symm⟩

theorem twist_counts (F : Frame f g a b c d) (F' : Frame f' g' a b d c)
    (h : ¬K.Adj c d) :
    connectingCount (H.map f ⊔ K.map g) = connectingCount (H.map f' ⊔ K.map g') ∧
      2 ^ (H.map f ⊔ K.map g).edgeSet.ncard = 2 ^ (H.map f' ⊔ K.map g').edgeSet.ncard := by
  have hd := frame_disjoint F H h
  have hd' := frame_disjoint F' H (show ¬K.Adj d c from fun e => h e.symm)
  have hc := joined_counts F hd
  have hc' := joined_counts F' hd'
  rw [wired_flip K d c, split_flip K d c] at hc'
  exact ⟨Nat.add_right_cancel (hc.trans hc'.symm),(joined_total hd).trans (joined_total hd').symm⟩

theorem twist_half (F : Frame f g a b c d) (F' : Frame f' g' a b d c) (h : ¬K.Adj c d) :
    IsHalfConnected (H.map f ⊔ K.map g) ↔ IsHalfConnected (H.map f' ⊔ K.map g') := by
  obtain ⟨h₁,h₂⟩ := twist_counts (H := H) F F' h
  unfold IsHalfConnected
  rw [h₁,h₂]

#print axioms twist_counts
#print axioms twist_half

end OMA.S_half_connected_spanning_subgraphs.Join
