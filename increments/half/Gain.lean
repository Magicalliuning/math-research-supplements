import Trim
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.GCongr

/-! A positive gain has a short witness. Forcing its bits in any wired
configuration and trimming b gives an explicit bound on the entire fiber. -/
namespace OMA.S_half_connected_spanning_subgraphs.Join.Switch
open SimpleGraph
open scoped Classical
variable {n : ℕ} {a b i j : Fin n} {G H : SimpleGraph (Fin n)}
variable {X : Set (Fin n)}

theorem impose (a b : Fin n) (E : Set (Sym2 (Fin n))) (he : E ⊆ H.edgeSet)
    (D : Set (SimpleGraph (Fin n)))
    (extra : ∀ A ∈ wired H a b, E ⊆ A.edgeSet → trim a b A ∈ D) :
    (wired H a b).ncard ≤ D.ncard * 2^(E.ncard+(H.incidenceSet b).ncard) := by
  let J := fromEdgeSet E
  have hj : J.edgeSet = E := by
    unfold J
    rw [edgeSet_fromEdgeSet]
    exact Set.ext fun _ => ⟨fun h => h.1,fun h => ⟨h,H.not_isDiag_of_mem_edgeSet (he h)⟩⟩
  have hle : J ≤ H := edgeSet_subset_edgeSet.mp (hj.symm ▸ he : J.edgeSet ⊆ H.edgeSet)
  let f G := trim a b (G ⊔ J)
  suffices (wired H a b).ncard ≤ D.ncard * 2^(E ∪ H.incidenceSet b).ncard from
    this.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Set.ncard_union_le _ _)))
  apply coding f
  · intro G hg
    have hG : G ⊔ J ∈ wired H a b := ⟨sup_le hg.1 hle,fun i =>
      (hg.2 i).imp (fun h => h.mono le_sup_left) (fun h => h.mono le_sup_left)⟩
    exact extra _ hG (by rw [edgeSet_sup,hj];exact Set.subset_union_right)
  · intro G hg i j h
    have hn : ¬J.Adj i j := by
      rw [← mem_edgeSet,hj]
      exact fun h' => h (Or.inl h')
    unfold f
    rw [trim_eq_off (sup_le hg.1 hle) _ _ _ _ (fun h' => h (Or.inr h')),sup_adj]
    exact or_iff_left hn

theorem path_gain (hab : a ≠ b)
    (hi : H.Adj a i ∧ ¬ H.Adj b i) (hj : H.Adj a j ∧ ¬ H.Adj b j)
    (ib : i ≠ b) (jb : j ≠ b) (hx : ¬(i ∈ X ↔ j ∈ X))
    (p : (inside a b H).Walk i j) :
    (wired H a b).ncard ≤ (cuts a b H X).ncard *
      2^(p.length+2+(H.incidenceSet b).ncard) := by
  let E : Set (Sym2 (Fin n)) := insert s(a,i) (insert s(a,j) (↑p.edges.toFinset))
  have he : E ⊆ H.edgeSet := by
    rintro e (rfl|rfl|h)
    · exact (mem_edgeSet _).mpr hi.1
    · exact (mem_edgeSet _).mpr hj.1
    · have hp := p.edges_subset_edgeSet (List.mem_toFinset.mp h)
      exact edgeSet_mono (show inside a b H ≤ H from fun _ _ h => h.1) hp
  have hsize : E.ncard ≤ p.length+2 := by
    unfold E
    have h1 := Set.ncard_insert_le s(a,i) (insert s(a,j) (↑p.edges.toFinset : Set _))
    have h2 := Set.ncard_insert_le s(a,j) (↑p.edges.toFinset : Set _)
    have h3 := p.edges.toFinset_card_le
    rw [p.length_edges] at h3
    rw [Set.ncard_coe_finset] at h2
    omega
  refine le_trans ?_ (Nat.mul_le_mul_left (cuts a b H X).ncard
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.add_le_add_right hsize (H.incidenceSet b).ncard)))
  apply impose a b E he
  intro A ha hsub
  refine ⟨trim_split hab ha,fun hc => hx (hc i j ?_ ?_ ?_)⟩
  · exact ⟨Or.inl (trim_keep a hab ib ((mem_edgeSet _).mp
      (hsub (Set.mem_insert _ _)))), fun hh => hi.2 (hh.mp hi.1)⟩
  · exact ⟨Or.inl (trim_keep a hab jb ((mem_edgeSet _).mp
      (hsub (Or.inr (Set.mem_insert _ _))))), fun hh => hj.2 (hh.mp hj.1)⟩
  · refine ⟨p.transfer _ ?_⟩
    intro e hp
    have hh := p.edges_subset_edgeSet hp
    have ha' := hsub (show e ∈ E from Or.inr (Or.inr (List.mem_toFinset.mpr hp)))
    revert hh ha'
    refine Sym2.inductionOn e ?_
    intro r s hH hA
    rw [mem_edgeSet] at hH hA ⊢
    exact ⟨trim_keep a hH.2.1.2 hH.2.2.2 hA,hH.2⟩

#print axioms path_gain
end OMA.S_half_connected_spanning_subgraphs.Join.Switch

namespace OMA.S_half_connected_spanning_subgraphs.Join.Switch
open SimpleGraph
open scoped Classical
variable {n : ℕ} {a b : Fin n} {H : SimpleGraph (Fin n)} {X : Set (Fin n)}

theorem gain_lower (hab : a ≠ b) (hd : Compressed a b H)
    (hw : 0 < (cuts a b H X).ncard) :
    (wired H a b).ncard ≤ (cuts a b H X).ncard * 2^(2*n) := by
  have htop := common_cut hab hd ((Set.ncard_pos (Set.toFinite _)).mp hw)
  by_contra! hsmall
  apply htop.2
  intro i j hi hj hr
  by_contra hbad
  have priv {v} (h : Single a b H (isolate H b) v) :
      (H.Adj a v ∧ ¬H.Adj b v) ∧ v ≠ b := by
    have e := h.1.resolve_right (fun e => e.2.1 rfl)
    exact ⟨⟨e.1,fun he => h.2 (iff_of_true e.1 he)⟩,e.2.2⟩
  have hle : inside a b (isolate H b) ≤ inside a b H := fun _ _ e => ⟨e.1.1,e.2⟩
  obtain ⟨p,hp⟩ := (hr.mono hle).exists_isPath
  have hh := path_gain hab (priv hi).1 (priv hj).1 (priv hi).2 (priv hj).2 hbad p
  have hs := hp.length_lt
  have hb : (H.incidenceSet b).ncard < n := by
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,card_incidenceSet_eq_degree]
    simpa using degree_lt_card_verts (G:=H) b
  rw [Fintype.card_fin] at hs
  exact (not_lt_of_ge (hh.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) (by omega))))) hsmall

/-- The lower bound is relative to the *larger* reliability. -/
theorem compression_floor (hab : a ≠ b) (hd : Compressed a b H) (hx : Clean a b X)
    (h : connectingCount H < connectingCount (move a b X H)) :
    connectingCount (move a b X H) ≤
      (connectingCount (move a b X H) - connectingCount H) * 2^(2*n) := by
  have hw := (same_totals hx H).2
  have he := split_plus_connected (move a b X H) a b
  have hc := assignment_count hab hd hx
  have hh := gain_lower hab hd (X:=X) (by omega)
  rw [hc,Nat.add_sub_cancel_left]
  omega

theorem half_floor (hab : a ≠ b) (hd : Compressed a b H) (hx : Clean a b X)
    (hg : IsHalfConnected (move a b X H)) (hn : ¬IsHalfConnected H) :
    2^H.edgeSet.ncard ≤ (connectingCount (move a b X H) - connectingCount H) * 2^(2*n+1) := by
  have ht := (same_totals hx H).1
  have hc := assignment_count hab hd hx
  unfold IsHalfConnected at hg hn
  have hf := compression_floor hab hd hx (by omega)
  rw [pow_succ 2 (2*n),← mul_assoc,← ht,← hg,mul_comm 2]
  exact Nat.mul_le_mul_right 2 hf

#print axioms gain_lower
#print axioms compression_floor
#print axioms half_floor
end OMA.S_half_connected_spanning_subgraphs.Join.Switch
