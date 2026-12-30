import TreePair

/-! Project to any quotient without counting parallel edges only once in the
input. The bound applies also to a fixed interior with additional random edges. -/
namespace OMA.S_half_connected_spanning_subgraphs.Opposite
open SimpleGraph Join FairStates
open scoped Classical
variable {n k : ℕ} {F H G D : SimpleGraph (Fin n)}
variable {α : Type} {c : Fin n → α}

lemma project (h : ∀ i j, F.Adj i j → c i=c j ∨ D.Adj i j)
    {i j : Fin n} (hr : F.Reachable i j) : (D.map c).Reachable (c i) (c j) := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact .refl _
  | @cons a b _ e _ ih =>
    by_cases he : c a=c b
    · rw [he];exact ih
    exact (map_adj_apply' ((h a b e).resolve_left he) he).reachable.trans ih

lemma mapped_edges [Finite α] (D : SimpleGraph (Fin n)) (c : Fin n → α) :
    (D.map c).edgeSet.ncard ≤ D.edgeSet.ncard := by
  have hs : (D.map c).edgeSet ⊆ Sym2.map c '' D.edgeSet := by
    intro e
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro he
      obtain ⟨_,x,y,hxy,ex,ey⟩ := (map_adj' c D a b).mp ((mem_edgeSet _).mp he)
      exact ⟨s(x,y),(mem_edgeSet _).mpr hxy,by rw [Sym2.map_mk,ex,ey]⟩
  exact (Set.ncard_le_ncard hs).trans (Set.ncard_image_le (Set.toFinite _))

theorem rank [Finite α] (hc : Function.Surjective c) (hf : F.Connected)
    (h : ∀ i j, F.Adj i j → c i=c j ∨ D.Adj i j) :
    Nat.card α ≤ D.edgeSet.ncard+1 := by
  have hh : (D.map c).Connected := by
    obtain ⟨x⟩ := hf.nonempty
    rw [connected_iff_exists_forall_reachable]
    refine ⟨c x,fun y => ?_⟩
    obtain ⟨z,rfl⟩ := hc y
    exact project h (hf x z)
  have he := hh.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_coe_set_eq] at he
  exact he.trans (Nat.add_le_add_right (mapped_edges D c) _)

def outside (G : SimpleGraph (Fin n)) (c : Fin n → α) : SimpleGraph (Fin n) where
  Adj i j := G.Adj i j ∧ c i≠c j
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

lemma rank_outside [Finite α] (hf : F.Connected) (hc : Function.Surjective c) :
    Nat.card α ≤ (outside F c).edgeSet.ncard+1 :=
  rank hc hf (fun _ _ h => or_iff_not_imp_left.mpr fun he => ⟨h,he⟩)

theorem completion (h : (H ⊔ D).Connected) :
    Nat.card H.ConnectedComponent ≤ D.edgeSet.ncard+1 := by
  refine rank (c:=H.connectedComponentMk) (fun a => a.exists_rep) h ?_
  intro i j he
  exact he.imp (fun e => ConnectedComponent.eq.mpr e.reachable) id

lemma outside_flip (hf : F ≤ G) (c : Fin n → α) :
    (outside (G \ F) c).edgeSet.ncard + (outside F c).edgeSet.ncard =
      (outside G c).edgeSet.ncard := by
  have he : outside (G \ F) c=outside G c \ outside F c := by
    ext i j
    change ((G.Adj i j ∧ ¬ F.Adj i j) ∧ c i≠c j) ↔
      ((G.Adj i j ∧ c i≠c j) ∧ ¬(F.Adj i j ∧ c i≠c j))
    tauto
  have hl : outside F c≤outside G c := fun _ _ e => ⟨hf e.1,e.2⟩
  rw [he,edgeSet_sdiff]
  exact Set.ncard_sdiff_add_ncard_of_subset (edgeSet_mono hl)

theorem partition_floor [Finite α] (hn : 4≤n) (hg : IsHalfConnected G) (hc : Function.Surjective c) :
    2*(Nat.card α-1) ≤ (outside G c).edgeSet.ncard := by
  obtain ⟨F,hf,h1,h2⟩ := connected_pair hn hg
  have hr := rank_outside h1 hc
  have hb := rank_outside h2 hc
  rw [← outside_flip hf c]
  omega

theorem component_floor (hn : 4≤n) (hg : IsHalfConnected G) (H : SimpleGraph (Fin n)) :
    2*(Nat.card H.ConnectedComponent-1) ≤ (G \ H).edgeSet.ncard := by
  have hs : Function.Surjective H.connectedComponentMk := fun a => a.exists_rep
  have h : outside G H.connectedComponentMk ≤ G \ H :=
    fun _ _ e => ⟨e.1,fun hh => e.2 (ConnectedComponent.eq.mpr hh.reachable)⟩
  exact (partition_floor hn hg hs).trans (Set.ncard_le_ncard (edgeSet_mono h))

#print axioms rank
#print axioms completion
#print axioms partition_floor
#print axioms component_floor
end OMA.S_half_connected_spanning_subgraphs.Opposite
