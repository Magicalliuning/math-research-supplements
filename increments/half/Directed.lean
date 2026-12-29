import Gain

/-! Directed differences between arbitrary reassignments of a compressed host.
A directed difference is a cut family on the other, possibly uncompressed, graph. -/

namespace OMA.S_half_connected_spanning_subgraphs.Join.Switch
open SimpleGraph
open scoped Classical
variable {n : ℕ} {a b i j : Fin n} {G H : SimpleGraph (Fin n)}
variable {X Z : Set (Fin n)}

lemma consistent_host (hz : Clean a b Z) :
    Consistent a b (move a b Z H) G X ↔ Consistent a b H G X := by
  have h (v) : Single a b (move a b Z H) G v ↔ Single a b H G v := by
    unfold Single
    by_cases e : v ∈ Z
    · rw [moved_a hz e, moved_b hz e, iff_comm (a:=H.Adj b v)]
    · rw [same_a hz e, same_b hz e]
  unfold Consistent
  simp only [h]

private lemma transfer_split (hab : a ≠ b) (hd : Compressed a b H) (hz : Clean a b Z)
    (hg : G ∈ splitSet (move a b Z H) a b) :
    route a b H Z G ∈ splitSet H a b ∧ Consistent a b H (route a b H Z G) Z := by
  have hc := compatible hd hz hg
  have hw := spread_clean hz H G
  refine ⟨⟨⟨(routed_sub hz hc).mpr hg.1.1, ?_⟩,
    uniform_preserves hab hw (spread_uniform _ _ _ _ _) hg.2⟩,
    (consistent_move hw).mpr hc⟩
  exact touch_back hw (by unfold route; rw [invol hw];exact hg.1.2)

private lemma transfer_back (hab : a ≠ b) (hz : Clean a b Z)
    (hg : G ∈ splitSet H a b) (hc : Consistent a b H G Z) :
    route a b H Z G ∈ splitSet (move a b Z H) a b := by
  have hw := spread_clean hz H G
  have h' : Consistent a b H (route a b H Z G) Z := (consistent_move hw).mpr hc
  refine ⟨⟨(routed_sub hz h').mp ?_,?_⟩,
    uniform_preserves hab hw (spread_uniform _ _ _ _ _) hg.2⟩
  · rw [twice hz H G]
    exact hg.1.1
  · exact touch_back hw (by unfold route;rw [invol hw];exact hg.1.2)

theorem directed_identity (hab : a ≠ b) (hd : Compressed a b H) (hz : Clean a b Z)
    (X : Set (Fin n)) :
    (cuts a b (move a b Z H) X).ncard = (cuts a b H X \ cuts a b H Z).ncard := by
  refine Set.ncard_congr (fun G _ => route a b H Z G) ?_
    (fun _ _ _ _ h => (twice hz H).injective h) ?_
  · rintro G ⟨hg,hbad⟩
    obtain ⟨hs,hz'⟩ := transfer_split hab hd hz hg
    exact ⟨⟨hs,fun hx => hbad ((consistent_host hz).mpr
      ((consistent_move (spread_clean hz H G)).mp hx))⟩,fun h => h.2 hz'⟩
  · rintro G ⟨⟨hg,hbad⟩,hno⟩
    have hc : Consistent a b H G Z := by
      by_contra hn; exact hno ⟨hg,hn⟩
    exact ⟨route a b H Z G,⟨transfer_back hab hz hg hc,fun h => hbad
      ((consistent_move (spread_clean hz H G)).mp ((consistent_host hz).mp h))⟩,
      twice hz H G⟩

lemma swap_inside (a b : Fin n) (G : SimpleGraph (Fin n)) :
    inside b a G = inside a b G := by
  ext i j
  simp only [inside]
  tauto

lemma swap_wired (a b : Fin n) (H : SimpleGraph (Fin n)) :
    wired H b a = wired H a b := by
  ext G
  exact and_congr Iff.rfl (forall_congr' fun _ => or_comm)

lemma swap_cuts (a b : Fin n) (H : SimpleGraph (Fin n)) (X : Set (Fin n)) :
    cuts b a H X = cuts a b H X := by
  have hs (G : SimpleGraph (Fin n)) (i : Fin n) :
      Single b a H G i ↔ Single a b H G i := by unfold Single;tauto
  have ht : splitSet H b a = splitSet H a b := by
    ext G
    unfold splitSet
    simp only [Set.mem_ofPred_eq,swap_wired a b H]
    exact and_congr Iff.rfl (not_congr ⟨Reachable.symm,Reachable.symm⟩)
  unfold cuts Consistent
  simp only [hs,ht,swap_inside a b]

/-- A private contact in the original compressed host. -/
def PrivateAt (a b : Fin n) (H : SimpleGraph (Fin n)) (i : Fin n) :=
  i ≠ b ∧ H.Adj a i ∧ ¬H.Adj b i

/-- Two private contacts are connected in the interior and their two labels
are different in X but identical in Z. -/
def Conflict (a b : Fin n) (H : SimpleGraph (Fin n)) (X Z : Set (Fin n)) :=
  ∃ i j, PrivateAt a b H i ∧ PrivateAt a b H j ∧ (inside a b H).Reachable i j ∧
    ¬(i ∈ X ↔ j ∈ X) ∧ (i ∈ Z ↔ j ∈ Z)

lemma conflict_of_state (hd : Compressed a b H)
    (h : (cuts a b H X \ cuts a b H Z).Nonempty) : Conflict a b H X Z := by
  obtain ⟨G,⟨hg,hbad⟩,hno⟩ := h
  have hc : Consistent a b H G Z := by
    by_contra hn; exact hno ⟨hg,hn⟩
  have priv (i) (hi : Single a b H G i) : PrivateAt a b H i := by
    have hn : ¬G.Adj a b := fun e => hg.2 e.reachable
    have hb : i ≠ b := by
      intro he;subst i;exact hi.1.elim hn (fun e => e.ne rfl)
    have ha : H.Adj a i := by
      rcases hi.1 with e|e
      · exact hg.1.1 e
      · exact hd _ (fun he => hn (he ▸ e.symm)) hb (hg.1.1 e)
    exact ⟨hb,ha,fun e => hi.2 (iff_of_true ha e)⟩
  by_contra h
  apply hbad
  intro i j hi hj hr
  by_contra hx
  have hle : inside a b G ≤ inside a b H := fun _ _ e => ⟨hg.1.1 e.1,e.2⟩
  exact h ⟨i,j,priv i hi,priv j hj,hr.mono hle,hx,hc _ _ hi hj hr⟩

#print axioms directed_identity
#print axioms conflict_of_state
end OMA.S_half_connected_spanning_subgraphs.Join.Switch

namespace OMA.S_half_connected_spanning_subgraphs.Join.Switch
open SimpleGraph
open scoped Classical
variable {n : ℕ} {a b i j : Fin n} {G H : SimpleGraph (Fin n)}
variable {X Z : Set (Fin n)}

/-- No compression assumption. Compare an arbitrary graph with a simultaneous
exchange of any collection of terminal incidences. -/
theorem exchange_identity (hab : a ≠ b) (hx : Clean a b X) (H : SimpleGraph (Fin n)) :
    connectingCount (move a b X H) + (cuts a b (move a b X H) X).ncard =
      connectingCount H + (cuts a b H X).ncard := by
  let J := move a b X H
  have he : (splitSet J a b \ cuts a b J X).ncard =
      (splitSet H a b \ cuts a b H X).ncard := by
    refine Set.ncard_congr (fun G _ => route a b H X G) ?_
      (fun _ _ _ _ h => (twice hx H).injective h) ?_
    · rintro G ⟨hg,hno⟩
      have hc : Consistent a b H G X := by
        by_contra hn; exact hno ⟨hg,fun h => hn ((consistent_host hx).mp h)⟩
      have hw := spread_clean hx H G
      refine ⟨⟨⟨(routed_sub hx hc).mpr hg.1.1, ?_⟩,
        uniform_preserves hab hw (spread_uniform _ _ _ _ _) hg.2⟩,
        fun h => h.2 ((consistent_move hw).mpr hc)⟩
      exact touch_back hw (by unfold route;rw [invol hw];exact hg.1.2)
    · rintro G ⟨hg,hno⟩
      have hc : Consistent a b H G X := by
        by_contra hn; exact hno ⟨hg,hn⟩
      refine ⟨_,⟨transfer_back hab hx hg hc,fun h => h.2 ?_⟩,twice hx H G⟩
      exact (consistent_host hx).mpr ((consistent_move (spread_clean hx H G)).mpr hc)
  have hsub (K : SimpleGraph (Fin n)) : cuts a b K X ⊆ splitSet K a b := fun _ h => h.1
  have h1 := Set.ncard_sdiff_add_ncard_of_subset (hsub H)
  have h2 := Set.ncard_sdiff_add_ncard_of_subset (hsub J)
  have h3 := split_plus_connected H a b
  have h4 := split_plus_connected J a b
  have ht : (wired J a b).ncard = (wired H a b).ncard := (same_totals hx H).2
  change connectingCount J + (cuts a b J X).ncard = _
  omega

def PairWitness (a b : Fin n) (H : SimpleGraph (Fin n)) (X : Set (Fin n)) :=
  ∃ i j, PrivateAt a b H i ∧ PrivateAt a b H j ∧ (inside a b H).Reachable i j ∧
    ¬(i ∈ X ↔ j ∈ X)

theorem witness_of_cut (hw : (cuts a b H X).Nonempty) :
    PairWitness a b H X ∨ PairWitness b a H X := by
  obtain ⟨G,hg,hbad⟩ := hw
  by_contra h
  apply hbad
  intro i j hi hj hr
  by_contra hx
  have hsub : inside a b G ≤ inside a b H := fun _ _ e => ⟨hg.1.1 e.1,e.2⟩
  have hgi : inside a b G ≤ G := fun _ _ e => e.1
  have priv {r s v} (e : G.Adj r v) (ne : ¬G.Adj r s)
      (hn : ¬(H.Adj r v ↔ H.Adj s v)) : PrivateAt r s H v :=
    ⟨fun eq => ne (eq ▸ e),hg.1.1 e,fun f => hn (iff_of_true (hg.1.1 e) f)⟩
  have hn : ¬G.Adj a b := fun e => hg.2 e.reachable
  have hn' : ¬G.Adj b a := fun e => hn e.symm
  rcases hi.1 with e|e <;> rcases hj.1 with f|f
  · exact h (.inl ⟨i,j,priv e hn hi.2,priv f hn hj.2,hr.mono hsub,hx⟩)
  · exact hg.2 (e.reachable.trans ((hr.mono hgi).trans f.symm.reachable))
  · exact hg.2 (f.reachable.trans ((hr.symm.mono hgi).trans e.symm.reachable))
  · exact h (.inr ⟨i,j,priv e hn' (fun hh => hi.2 hh.symm),
      priv f hn' (fun hh => hj.2 hh.symm),by rw [swap_inside a b];exact hr.mono hsub,hx⟩)

private lemma one_side (hab : a ≠ b) (hw : PairWitness a b H X) :
    (wired H a b).ncard ≤ (cuts a b H X).ncard * 2^(2*n) := by
  obtain ⟨i,j,hi,hj,hr,hx⟩ := hw
  obtain ⟨p,hp⟩ := hr.exists_isPath
  have hh := path_gain hab hi.2 hj.2 hi.1 hj.1 hx p
  have hs := hp.length_lt
  have hb : (H.incidenceSet b).ncard < n := by
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,card_incidenceSet_eq_degree]
    simpa using degree_lt_card_verts (G:=H) b
  rw [Fintype.card_fin] at hs
  exact hh.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))

theorem arbitrary_floor (hab : a ≠ b) (hw : (cuts a b H X).Nonempty) :
    (wired H a b).ncard ≤ (cuts a b H X).ncard * 2^(2*n) := by
  rcases witness_of_cut hw with h|h
  · exact one_side hab h
  · have hh := one_side hab.symm h
    rwa [swap_wired a b,swap_cuts a b] at hh

theorem cut_nonempty_iff (hab : a ≠ b) (ht : touches H a b) :
    (cuts a b H X).Nonempty ↔ PairWitness a b H X ∨ PairWitness b a H X := by
  refine ⟨witness_of_cut,fun h => ?_⟩
  have hp : 0 < (wired H a b).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨H,le_rfl,ht⟩
  have hh : (wired H a b).ncard ≤ (cuts a b H X).ncard * 2^(2*n) := by
    rcases h with h|h
    · exact one_side hab h
    · have hk := one_side hab.symm h
      rwa [swap_wired a b,swap_cuts a b] at hk
  exact (Set.ncard_pos (Set.toFinite _)).mp (Nat.pos_of_mul_pos_right (hp.trans_le hh))

#print axioms exchange_identity
#print axioms arbitrary_floor
#print axioms cut_nonempty_iff
end OMA.S_half_connected_spanning_subgraphs.Join.Switch
