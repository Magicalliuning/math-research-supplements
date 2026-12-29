import Rails

/-! An infinite family of unit differences, together with a uniform
exclusion from half even after attaching an arbitrary triple partner. -/
namespace OMA.S_half_connected_spanning_subgraphs.Join.Rails.Network
open SimpleGraph Triple
open scoped Classical

lemma new_ne {n : ℕ} {G : SimpleGraph (Fin n)} {u x : Fin n}
    (h : (sprout G u).Adj 0 x.succ) : x = u := by
  rcases h with h|h
  · exact (no_zero _ _ h.symm).elim
  · have he : (0=u.succ ∧ x.succ=0) ∨ (x.succ=u.succ ∧ (0 : Fin (n+1))=0) := h.2
    rcases he with ⟨_,he⟩|⟨he,_⟩
    · exact (x.succ_ne_zero he).elim
    · exact Fin.succ_injective _ he

lemma old_ne {n : ℕ} {G : SimpleGraph (Fin n)} {u x y : Fin n}
    (h : (sprout G u).Adj y.succ x.succ) : G.Adj y x := by
  rcases h with h|h
  · exact SimpleGraph.map_adj_apply (f:=up n) |>.mp h
  · have he : (y.succ=u.succ ∧ x.succ=0) ∨ (x.succ=u.succ ∧ y.succ=0) := h.2
    exact (he.elim (fun h' => x.succ_ne_zero h'.2) (fun h' => y.succ_ne_zero h'.2)).elim

lemma labels (N : Network) : N.next.a ≠ N.next.x ∧ N.next.b ≠ N.next.x := by
  exact ⟨fun h => N.x.succ_ne_zero (Fin.succ_injective _ h.symm),
    fun h => N.x.succ.succ_ne_zero h.symm⟩

lemma clear_after (N : Network) (ha : N.a ≠ N.x) (hb : N.b ≠ N.x) : N.next.Clear := by
  have hx := N.labels
  refine ⟨hx.1,hx.2,?_,?_⟩
  · rintro (e|e)
    · exact ha (new_ne (old_ne e)).symm
    · have he : (N.next.a=N.next.a ∧ N.next.x=N.next.b) ∨
          (N.next.x=N.next.a ∧ N.next.a=N.next.b) := e.2
      exact he.elim (fun u => hx.2 u.2.symm) (fun u => hx.1 u.1.symm)
  · rintro (e|e)
    · exact hb (Fin.succ_injective _ (new_ne e)).symm
    · have he : (N.next.b=N.next.a ∧ N.next.x=N.next.b) ∨
          (N.next.x=N.next.a ∧ N.next.b=N.next.b) := e.2
      exact he.elim (fun u => hx.2 u.2.symm) (fun u => hx.1 u.1.symm)

def seed : Network :=
  ⟨2,sprout (⊥ : SimpleGraph (Fin 1)) 0,0,(0:Fin 1).succ,(0:Fin 1).succ⟩

lemma seed_D : seed.D = 1 := by
  let H := (⊥ : SimpleGraph (Fin 1))
  have h : Z H {0} = 1 := by
    have hz : {G | G ≤ H ∧ Serves {0} G} = {H} := by
      ext G
      constructor
      · intro hg;exact le_bot_iff.mp hg.1
      · rintro rfl
        refine ⟨le_rfl,fun i => ⟨0,rfl,?_⟩⟩
        exact reachable_bot.mpr (Subsingleton.elim _ _)
    exact (show Z H {0} = _ from congrArg Set.ncard hz).trans (Set.ncard_singleton H)
  have ht := new_count H 0 {0}
  have hs := old_count H 0 {0}
  have hu : liftRoots ({0} : Set (Fin 1)) = {(0:Fin 1).succ} := by
    unfold liftRoots; simp
  simp only [hu,Set.insert_eq_of_mem (Set.mem_singleton _),h] at ht
  rw [hu,h] at hs
  change Delta (sprout H 0) 0 (0:Fin 1).succ (0:Fin 1).succ = 1
  rw [sign_eq,Set.insert_eq_of_mem (Set.mem_singleton _),ht,hs]
  decide

def leftClose (N : Network) := N.graph ⊔ link N.a N.x
def rightClose (N : Network) := N.graph ⊔ link N.b N.x

theorem close_gap (N : Network) (hc : N.Clear) :
    2^N.leftClose.edgeSet.ncard = 2*N.T ∧ 2^N.rightClose.edgeSet.ncard = 2*N.T ∧
    (connectingCount N.leftClose : ℤ) - connectingCount N.rightClose = N.D ∧
    connectingCount N.leftClose ≤ 2*N.U ∧ connectingCount N.rightClose ≤ 2*N.U := by
  have h1 : connectingCount N.leftClose = N.L + N.C := by
    unfold leftClose L C; rw [more_links hc.1 hc.2.2.1,pair]
  have h2 : connectingCount N.rightClose = N.R + N.C := by
    unfold rightClose R C; rw [more_links hc.2.1 hc.2.2.2,pair]
  have h3 : N.D = (N.L:ℤ)-N.R := sign_eq _ _ _ _
  have h4 := bounds N
  exact ⟨twice_total _ hc.1 hc.2.2.1,twice_total _ hc.2.1 hc.2.2.2,
    by omega,by omega,by omega⟩

theorem consecutive (k : ℕ) :
    ∃ G H : SimpleGraph (Fin (2+2*(8+k))), G.edgeSet.ncard = H.edgeSet.ncard ∧
      connectingCount G = connectingCount H + 1 ∧
      2*connectingCount G < 2^G.edgeSet.ncard := by
  let N := seed.rounds (8+k)
  have hs : N.size = 2 + 2*(8+k) := (seed.grow (8+k)).2.1
  rw [← hs]
  refine ⟨N.leftClose,N.rightClose,?_⟩
  have hc : N.Clear := by
    have he : N = (seed.rounds (6+k)).next.next := by
      unfold N
      rw [show 8+k = 6+k+1+1 by omega,rounds,rounds]
    rw [he]
    exact clear_after _ (labels _).1 (labels _).2
  obtain ⟨h1,h2,h3,h4,_⟩ := close_gap N hc
  have hp : N.D = 1 := (seed.grow (8+k)).1.trans seed_D
  have hh : 2*N.U < N.T := seed.eight k
  exact ⟨(pow_right_strictMono₀ (by decide : (1:ℕ)<2)).injective (h1.trans h2.symm),
    by omega,by omega⟩

theorem no_partner {l n : ℕ} {K : SimpleGraph (Fin l)} {c d y : Fin l}
    (N : Network) (k : ℕ) (f : Fin (N.rounds (8+k)).size ↪ Fin n) (g : Fin l ↪ Fin n)
    (h : Frame3 f g (N.rounds (8+k)).a (N.rounds (8+k)).b (N.rounds (8+k)).x c d y)
    (hd : Disjoint ((N.rounds (8+k)).graph.map f) (K.map g)) :
    2 * connectingCount ((N.rounds (8+k)).graph.map f ⊔ K.map g) <
      2 ^ ((N.rounds (8+k)).graph.map f ⊔ K.map g).edgeSet.ncard := by
  let M := N.rounds (8+k)
  have he : connectingCount (M.graph.map f ⊔ K.map g) ≤ M.U * 2^K.edgeSet.ncard := by
    unfold connectingCount U Z ways
    rw [count_pairs hd (fun G => G.Connected), ← all_count K, ← Set.ncard_prod]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro ⟨A,B⟩ ⟨hA,hB,hh⟩
    have hu := ((triple_connected h).mp hh).1
    refine ⟨⟨hA,?_⟩,hB⟩
    intro i
    rcases hu i with hr|hr|hr
    · exact ⟨M.a,.inl rfl,hr⟩
    · exact ⟨M.b,.inr (.inl rfl),hr⟩
    · exact ⟨M.x,.inr (.inr rfl),hr⟩
  rw [joined_total hd]
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 he)
  rw [← mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (eight N k) (Nat.two_pow_pos _)

#print axioms close_gap
#print axioms consecutive
#print axioms no_partner
end OMA.S_half_connected_spanning_subgraphs.Join.Rails.Network
