import Contact

/-! Exact transfer of all assignments to the separated states of one
compressed host, including the case of shared terminal neighbors. -/
namespace OMA.S_half_connected_spanning_subgraphs.Join.Switch
open SimpleGraph
open scoped Classical
variable {n : ℕ} {a b i j : Fin n} {G H : SimpleGraph (Fin n)}
variable {X Z : Set (Fin n)}

def Compressed (a b : Fin n) (H : SimpleGraph (Fin n)) :=
  ∀ i, i ≠ a → i ≠ b → H.Adj b i → H.Adj a i

theorem compress (G : SimpleGraph (Fin n)) (a b : Fin n) :
    ∃ H X, Compressed a b H ∧ Clean a b X ∧ move a b X H = G := by
  let X := {i | i ≠ a ∧ i ≠ b ∧ G.Adj b i ∧ ¬ G.Adj a i}
  have hx : Clean a b X := ⟨fun h => h.1 rfl,fun h => h.2.1 rfl⟩
  refine ⟨move a b X G,X,?_,hx,invol hx G⟩
  intro i hi hj
  by_cases h : i ∈ X
  · rw [moved_a hx h]
    exact fun _ => h.2.2.1
  rw [same_a hx h,same_b hx h]
  exact fun hb => Classical.byContradiction fun ha => h ⟨hi,hj,hb,ha⟩

lemma compatible (hd : Compressed a b H) (hx : Clean a b X)
    (hg : G ∈ splitSet (move a b X H) a b) : Consistent a b H G X := by
  have hle := hg.1.1
  have hsep := hg.2
  have hne : ¬ G.Adj a b := fun h => hsep h.reachable
  have sel (r) (hr : Single a b H G r) :
      (r ∈ X → G.Adj b r) ∧ (r ∉ X → G.Adj a r) := by
    have ra : r ≠ a := by
      intro he; subst r
      exact hr.1.elim (fun h => h.ne rfl) (fun h => hne h.symm)
    have rb : r ≠ b := by
      intro he; subst r
      exact hr.1.elim hne (fun h => h.ne rfl)
    have nh : ¬H.Adj b r := fun h => hr.2 (iff_of_true (hd r ra rb h) h)
    constructor
    · intro h
      exact hr.1.resolve_left (fun e => nh ((moved_a hx h).mp (hle e)))
    · intro h
      exact hr.1.resolve_right (fun e => nh ((same_b hx h).mp (hle e)))
  intro i j hi hj r
  have e := r.mono (show inside a b G ≤ G from fun _ _ h => h.1)
  constructor
  · intro h
    by_contra hj'
    exact hsep (((sel j hj).2 hj').reachable.trans
      (e.symm.trans ((sel i hi).1 h).symm.reachable))
  · intro h
    by_contra hi'
    exact hsep (((sel i hi).2 hi').reachable.trans
      (e.trans ((sel j hj).1 h).symm.reachable))

def cuts (a b : Fin n) (H : SimpleGraph (Fin n)) (X : Set (Fin n)) :=
  {G | G ∈ splitSet H a b ∧ ¬ Consistent a b H G X}

private lemma routed_ok (hab : a ≠ b) (hx : Clean a b X) (H : SimpleGraph (Fin n))
    (ht : touches G a b) (hs : ¬G.Reachable a b) :
    touches (route a b H X G) a b ∧ ¬(route a b H X G).Reachable a b := by
  have hz := spread_clean hx H G
  exact ⟨touch_back hz (by unfold route; rw [invol hz];exact ht),
    uniform_preserves hab hz (spread_uniform _ _ _ _ _) hs⟩

theorem split_transfer (hab : a ≠ b) (hd : Compressed a b H) (hx : Clean a b X) :
    (splitSet (move a b X H) a b).ncard + (cuts a b H X).ncard =
      (splitSet H a b).ncard := by
  have hs : cuts a b H X ⊆ splitSet H a b := fun _ h => h.1
  have he : (splitSet (move a b X H) a b).ncard =
      (splitSet H a b \ cuts a b H X).ncard := by
    refine Set.ncard_congr (fun G _ => route a b H X G) ?_
      (fun _ _ _ _ h => (twice hx H).injective h) ?_
    · intro G hg
      have hc := compatible hd hx hg
      obtain ⟨ht,hn⟩ := routed_ok hab hx H hg.1.2 hg.2
      exact ⟨⟨⟨(routed_sub hx hc).mpr hg.1.1,ht⟩,hn⟩,
        fun h => h.2 ((consistent_move (spread_clean hx H G)).mpr hc)⟩
    · rintro G ⟨hg,hno⟩
      have hc : Consistent a b H G X := by
        by_contra hn
        exact hno ⟨hg,hn⟩
      obtain ⟨ht,hn⟩ := routed_ok hab hx H hg.1.2 hg.2
      have hr : Consistent a b H (route a b H X G) X :=
        (consistent_move (spread_clean hx H G)).mpr hc
      refine ⟨route a b H X G,⟨⟨(routed_sub hx hr).mp ?_,ht⟩,hn⟩,twice hx H G⟩
      rw [twice hx H G]
      exact hg.1.1
  rw [he]
  exact Set.ncard_sdiff_add_ncard_of_subset hs

theorem assignment_count (hab : a ≠ b) (hd : Compressed a b H) (hx : Clean a b X) :
    connectingCount (move a b X H) = connectingCount H + (cuts a b H X).ncard := by
  have ht := (same_totals hx H).2
  have hb := split_transfer hab hd hx
  have h1 := split_plus_connected H a b
  have h2 := split_plus_connected (move a b X H) a b
  omega

theorem half_assignment (hab : a ≠ b) (hd : Compressed a b H) (hx : Clean a b X) :
    IsHalfConnected (move a b X H) ↔
      2 * (connectingCount H + (cuts a b H X).ncard) = 2 ^ H.edgeSet.ncard := by
  unfold IsHalfConnected
  rw [assignment_count hab hd hx,(same_totals hx H).1]

theorem half_iff_cut_weight (hab : a ≠ b) :
    (∃ G : SimpleGraph (Fin n), IsHalfConnected G) ↔
      ∃ H X, Compressed a b H ∧ Clean a b X ∧
        2 * (connectingCount H + (cuts a b H X).ncard) = 2 ^ H.edgeSet.ncard := by
  constructor
  · rintro ⟨G,hg⟩
    obtain ⟨H,X,hd,hx,rfl⟩ := compress G a b
    exact ⟨H,X,hd,hx,(half_assignment hab hd hx).mp hg⟩
  · rintro ⟨H,X,hd,hx,he⟩
    exact ⟨_,(half_assignment hab hd hx).mpr he⟩

#print axioms split_transfer
#print axioms assignment_count
#print axioms half_iff_cut_weight
end OMA.S_half_connected_spanning_subgraphs.Join.Switch

namespace OMA.S_half_connected_spanning_subgraphs.Join.Switch
theorem infinite_iff :
    {n : ℕ | ∃ G : SimpleGraph (Fin n), IsHalfConnected G}.Infinite ↔
    ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ ∃ H : Piece k, ∃ X, Compressed (s k) (t k) H ∧
      Clean (s k) (t k) X ∧
      2 * (connectingCount H + (cuts (s k) (t k) H X).ncard) = T H := by
  constructor
  · intro hi N
    by_contra hn
    apply hi
    refine (Set.finite_Iic (N+2)).subset ?_
    intro n h
    show n ≤ N+2
    by_contra! he
    obtain ⟨k,rfl⟩ := (show ∃ k, n=k+2 from ⟨n-2,by omega⟩)
    exact hn ⟨k,by omega,(half_iff_cut_weight (st_ne k)).mp h⟩
  · intro hu hfin
    obtain ⟨N,hN⟩ := hfin.bddAbove
    obtain ⟨k,hk,h⟩ := hu N
    have hn : k+2 ≤ N := hN ((half_iff_cut_weight (st_ne k)).mpr h)
    omega

theorem profile_iff (k q x y : ℕ) :
    (∃ G : Piece k, Free G ∧ q * Y G = x * T G ∧ q * B G = y * T G) ↔
      ∃ H : Piece k, ∃ X, Compressed (s k) (t k) H ∧ Clean (s k) (t k) X ∧
        Free H ∧ q * Y H = x * T H ∧
        q * B H = y * T H + q * (cuts (s k) (t k) H X).ncard := by
  have aux (H : Piece k) (X) (hd : Compressed (s k) (t k) H) (hx : Clean (s k) (t k) X) :
      let G := move (s k) (t k) X H
      (Free G ∧ q * Y G = x * T G ∧ q * B G = y * T G) ↔
      (Free H ∧ q * Y H = x * T H ∧
        q * B H = y * T H + q * (cuts (s k) (t k) H X).ncard) := by
    dsimp only
    have hb := split_transfer (st_ne k) hd hx
    unfold Free Y T B
    rw [same_a hx hx.2,(same_totals hx H).1,(same_totals hx H).2,← hb, mul_add]
    simp only [Nat.add_right_cancel_iff]
  constructor
  · rintro ⟨G,hG⟩
    obtain ⟨H,X,hd,hx,rfl⟩ := compress G (s k) (t k)
    exact ⟨H,X,hd,hx,(aux H X hd hx).mp hG⟩
  · rintro ⟨H,X,hd,hx,h⟩
    exact ⟨_,(aux H X hd hx).mpr h⟩

#print axioms infinite_iff
#print axioms profile_iff
end OMA.S_half_connected_spanning_subgraphs.Join.Switch
