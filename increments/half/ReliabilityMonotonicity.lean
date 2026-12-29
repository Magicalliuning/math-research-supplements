import GeneralStructure

/-! Strict monotonicity of all-terminal reliability `c(G) / 2^|E(G)|` on connected
finite simple graphs of order `n ≥ 2`, and subgraph-antichain / edge-perturbation
theorems for half-connected graphs.

Main results:
* `connCount_add_edge_strict_gt`: for every connected graph `G` on `V` with `|V| ≥ 2`
  and every non-edge `u ≠ v`, `2 * connCount G < connCount (G ⊔ fromEdgeSet {s(u, v)})`.
* `rel_strict_mono`: whenever `|V| ≥ 2`, `G.Connected`, and `G < H`,
  `connCount G * 2 ^ H.edgeSet.ncard < connCount H * 2 ^ G.edgeSet.ncard`.
* `half_antichain`: for `n ≥ 2`, no two comparable graphs `G < H : SimpleGraph (Fin n)`
  can both be half-connected.
* `half_add_edge_gt_half`: adding any edge to a half-connected graph (`n ≥ 2`)
  strictly raises reliability above `1/2`.
* `half_del_edge_lt_half`: deleting any edge from a half-connected graph (`n ≥ 3`)
  strictly lowers reliability below `1/2`.
* `supergraph_gt_half_not_half` / `subgraph_lt_half_not_half`: reliability `> 1/2`
  propagates strictly upward to all supergraphs (`¬ IsHalfConnected H` for `G ≤ H`),
  and reliability `< 1/2` propagates strictly downward to all connected subgraphs. -/
namespace OMA.S_half_connected_spanning_subgraphs.Monotonicity
open SimpleGraph Finset Degenerate Structure
open scoped Classical

private lemma fromEdgeSet_pair_edgeSet {V : Type*} {u v : V} (huv : u ≠ v) :
    (SimpleGraph.fromEdgeSet {s(u, v)}).edgeSet = {s(u, v)} := by
  rw [edgeSet_fromEdgeSet]
  ext e
  simp only [Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl, _⟩; rfl
  · rintro rfl; exact ⟨rfl, by simpa [Sym2.mk_isDiag_iff] using huv⟩

private lemma fromEdgeSet_pair_adj {V : Type*} {u v x y : V} (huv : u ≠ v) :
    (SimpleGraph.fromEdgeSet {s(u, v)}).Adj x y ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  simp only [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff, ne_eq]
  constructor
  · rintro ⟨h, _⟩; exact h
  · intro h
    refine ⟨h, ?_⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact huv; exact huv.symm]

private lemma sup_pair_edgeSet_ncard {V : Type*} [Fintype V] (G : SimpleGraph V)
    {u v : V} (huv : u ≠ v) (hnuv : ¬ G.Adj u v) :
    (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).edgeSet.ncard = G.edgeSet.ncard + 1 := by
  rw [edgeSet_sup, fromEdgeSet_pair_edgeSet huv]
  have hnot : s(u, v) ∉ G.edgeSet := fun hmem => hnuv ((mem_edgeSet _).mp hmem)
  rw [Set.union_comm, ← Set.insert_eq, Set.ncard_insert_of_notMem hnot (Set.toFinite _)]

private lemma deleteEdges_sup_pair {V : Type*} (H : SimpleGraph V) {u v : V}
    (huv : u ≠ v) (hnuv : ¬ H.Adj u v) :
    (H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).deleteEdges {s(u, v)} = H := by
  ext x y
  simp only [deleteEdges_adj, sup_adj, fromEdgeSet_pair_adj huv, Set.mem_singleton_iff,
    Sym2.eq_iff, not_or]
  constructor
  · rintro ⟨h1 | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, hne1, hne2⟩
    · exact h1
    · exact (hne1 ⟨rfl, rfl⟩).elim
    · exact (hne2 ⟨rfl, rfl⟩).elim
  · intro hxy
    refine ⟨Or.inl hxy, ?_, ?_⟩
    · rintro ⟨rfl, rfl⟩; exact hnuv hxy
    · rintro ⟨rfl, rfl⟩; exact hnuv hxy.symm

private lemma walk_reach_ub {V : Type*} (T : SimpleGraph V) {u b : V} :
    ∀ {x z : V}, T.Walk x z →
      ((T.deleteEdges {s(u, b)}).Reachable u x ∨ (T.deleteEdges {s(u, b)}).Reachable b x) →
      (T.deleteEdges {s(u, b)}).Reachable u z ∨ (T.deleteEdges {s(u, b)}).Reachable b z := by
  intro x z w
  induction w with
  | nil => exact id
  | @cons x y z hxy wyz ih =>
    intro hreach
    apply ih
    by_cases he : s(x, y) = s(u, b)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Reachable.refl _)
      · exact Or.inl (Reachable.refl _)
    · have hadj : (T.deleteEdges {s(u, b)}).Adj x y := deleteEdges_adj.mpr ⟨hxy, he⟩
      rcases hreach with hu | hb
      · exact Or.inl (hu.trans hadj.reachable)
      · exact Or.inr (hb.trans hadj.reachable)

private lemma exists_splitting_subgraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected) {u v : V} (huv : u ≠ v) :
    ∃ F : SimpleGraph V, F ≤ G ∧ ¬ F.Connected ∧
      (F ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Connected := by
  let ConnSub := univ.filter (fun T : SimpleGraph V => T ≤ G ∧ T.Connected)
  have hG_mem : G ∈ ConnSub := mem_filter.mpr ⟨mem_univ G, le_rfl, hconn⟩
  obtain ⟨T, hT_mem, hT_min⟩ := Finset.exists_min_image ConnSub (fun T => T.edgeSet.ncard) ⟨G, hG_mem⟩
  have hT_le : T ≤ G := (mem_filter.mp hT_mem).2.1
  have hT_conn : T.Connected := (mem_filter.mp hT_mem).2.2
  obtain ⟨p⟩ := hT_conn u v
  have ⟨w, hw_path⟩ : ∃ w : T.Walk u v, w.IsPath := ⟨p.toPath.1, p.toPath.2⟩
  cases w with
  | nil => exact (huv rfl).elim
  | @cons _ b _ hub w_tail =>
    let F := T.deleteEdges {s(u, b)}
    have hF_le_T : F ≤ T := T.deleteEdges_le {s(u, b)}
    have hF_le_G : F ≤ G := hF_le_T.trans hT_le
    have hub_mem : s(u, b) ∈ T.edgeSet := (mem_edgeSet _).mpr hub
    have hF_edges : F.edgeSet.ncard + 1 = T.edgeSet.ncard := by
      have hset : F.edgeSet = T.edgeSet \ {s(u, b)} := T.edgeSet_deleteEdges {s(u, b)}
      rw [hset, ← Set.ncard_insert_of_notMem (Set.notMem_sdiff_of_mem (Set.mem_singleton _))
        (Set.toFinite _), Set.insert_sdiff_singleton, Set.insert_eq_of_mem hub_mem]
    have hF_not_conn : ¬ F.Connected := by
      intro hFc
      have hF_mem : F ∈ ConnSub := mem_filter.mpr ⟨mem_univ F, hF_le_G, hFc⟩
      have hle := hT_min F hF_mem
      omega
    have hu_not_in_tail : u ∉ w_tail.support := (List.nodup_cons.mp hw_path.support_nodup).1
    have hF_bv : F.Reachable b v := by
      refine ⟨w_tail.transfer F fun e hmem => ?_⟩
      induction e using Sym2.inductionOn with
      | _ x y =>
        rw [T.edgeSet_deleteEdges {s(u, b)}]
        refine ⟨(mem_edgeSet _).mpr (w_tail.adj_of_mem_edges hmem), ?_⟩
        intro heq
        rw [Set.mem_singleton_iff] at heq
        rw [heq] at hmem
        exact hu_not_in_tail (w_tail.fst_mem_support_of_mem_edges hmem)
    have hF_reach_ub : ∀ z : V, F.Reachable u z ∨ F.Reachable b z := by
      intro z
      obtain ⟨wz⟩ := hT_conn u z
      exact walk_reach_ub T wz (Or.inl (Reachable.refl u))
    let F' := F ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
    have hF'_conn : F'.Connected := by
      refine (connected_iff_exists_forall_reachable F').mpr ⟨u, fun z => ?_⟩
      have h_uv : F'.Adj u v := Or.inr ((fromEdgeSet_pair_adj huv).mpr (Or.inl ⟨rfl, rfl⟩))
      rcases hF_reach_ub z with hu | hb
      · exact hu.mono le_sup_left
      · exact (h_uv.reachable.trans (hF_bv.symm.mono le_sup_left)).trans (hb.mono le_sup_left)
    exact ⟨F, hF_le_G, hF_not_conn, hF'_conn⟩

/-- Adding any non-edge to a connected graph on `|V| ≥ 2` strictly more than doubles
the number of connected spanning subgraphs. -/
theorem connCount_add_edge_strict_gt {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected) {u v : V} (huv : u ≠ v) (hnuv : ¬ G.Adj u v) :
    2 * connCount G < connCount (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) := by
  let G' := G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  let S1 := {H : SimpleGraph V | H ≤ G ∧ H.Connected}
  let S2 := (fun H : SimpleGraph V => H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) '' S1
  let AllConn := {K : SimpleGraph V | K ≤ G' ∧ K.Connected}
  have hS1_sub : S1 ⊆ AllConn := fun H ⟨hHG, hHc⟩ => ⟨hHG.trans le_sup_left, hHc⟩
  have hS2_sub : S2 ⊆ AllConn := by
    rintro K ⟨H, ⟨hHG, hHc⟩, rfl⟩
    exact ⟨sup_le (hHG.trans le_sup_left) le_sup_right, hHc.mono le_sup_left⟩
  have hdisj : Disjoint S1 S2 := by
    rw [Set.disjoint_left]
    rintro K ⟨hKG, _⟩ ⟨H, _, rfl⟩
    have hadj : (H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Adj u v :=
      Or.inr ((fromEdgeSet_pair_adj huv).mpr (Or.inl ⟨rfl, rfl⟩))
    exact hnuv (hKG hadj)
  have hS2_card : S2.ncard = S1.ncard := by
    refine Set.InjOn.ncard_image ?_
    rintro H1 ⟨hH1, _⟩ H2 ⟨hH2, _⟩ heq
    have h1 : ¬ H1.Adj u v := fun h => hnuv (hH1 h)
    have h2 : ¬ H2.Adj u v := fun h => hnuv (hH2 h)
    have hd := congrArg (fun M : SimpleGraph V => M.deleteEdges {s(u, v)}) heq
    rwa [deleteEdges_sup_pair H1 huv h1, deleteEdges_sup_pair H2 huv h2] at hd
  obtain ⟨F, hFG, hF_nc, hF'_conn⟩ := exists_splitting_subgraph G hconn huv
  let F' := F ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  have hF'_mem : F' ∈ AllConn := ⟨sup_le (hFG.trans le_sup_left) le_sup_right, hF'_conn⟩
  have hF'_not1 : F' ∉ S1 := by
    rintro ⟨hFG', _⟩
    have hadj : F'.Adj u v := Or.inr ((fromEdgeSet_pair_adj huv).mpr (Or.inl ⟨rfl, rfl⟩))
    exact hnuv (hFG' hadj)
  have hF'_not2 : F' ∉ S2 := by
    rintro ⟨H, ⟨hHG, hHc⟩, heq⟩
    have hnuv_F : ¬ F.Adj u v := fun h => hnuv (hFG h)
    have hnuv_H : ¬ H.Adj u v := fun h => hnuv (hHG h)
    have hd := congrArg (fun M : SimpleGraph V => M.deleteEdges {s(u, v)}) heq
    rw [deleteEdges_sup_pair H huv hnuv_H, deleteEdges_sup_pair F huv hnuv_F] at hd
    exact hF_nc (hd ▸ hHc)
  have hlt : (S1 ∪ S2).ncard < AllConn.ncard := by
    refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
    refine ⟨Set.union_subset hS1_sub hS2_sub, fun hsub => ?_⟩
    rcases hsub hF'_mem with h1 | h2
    · exact hF'_not1 h1
    · exact hF'_not2 h2
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hS2_card] at hlt
  have h1 : S1.ncard = connCount G := rfl
  have h2 : AllConn.ncard = connCount (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) := rfl
  rw [h1, h2] at hlt
  omega

/-- Strict monotonicity of reliability `connCount G / 2^|E(G)|` along proper subgraph
inclusions `G < H` whenever `G` is connected. -/
theorem rel_strict_mono {V : Type*} [Fintype V] {G H : SimpleGraph V}
    (hconn : G.Connected) (hGH : G < H) :
    connCount G * 2 ^ H.edgeSet.ncard < connCount H * 2 ^ G.edgeSet.ncard := by
  have hsub_ne : ∀ (k : ℕ) (G : SimpleGraph V),
      G.Connected → G ≤ H → (H.edgeSet \ G.edgeSet).ncard = k → G < H →
      connCount G * 2 ^ H.edgeSet.ncard < connCount H * 2 ^ G.edgeSet.ncard := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro G hc hle hk hlt
      have hne : (H.edgeSet \ G.edgeSet).Nonempty := by
        by_contra hempty
        have hdiff_empty : H.edgeSet \ G.edgeSet = ∅ := Set.not_nonempty_iff_eq_empty.mp hempty
        have hHeq : H.edgeSet ⊆ G.edgeSet := Set.sdiff_eq_empty.mp hdiff_empty
        have heq : G = H := edgeSet_injective (Set.Subset.antisymm (edgeSet_mono hle) hHeq)
        exact hlt.ne heq
      obtain ⟨e, he_mem⟩ := hne
      induction e using Sym2.inductionOn with
      | _ u v =>
        have huv : u ≠ v := H.ne_of_adj ((mem_edgeSet _).mp he_mem.1)
        have hHuv : H.Adj u v := (mem_edgeSet _).mp he_mem.1
        have hGnuv : ¬ G.Adj u v := fun h => he_mem.2 ((mem_edgeSet _).mpr h)
        let G' := G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
        have hG'_le : G' ≤ H := sup_le hle (by
          intro x y hxy
          rcases (fromEdgeSet_pair_adj huv).mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hHuv
          · exact hHuv.symm)
        have hG'_edges : G'.edgeSet.ncard = G.edgeSet.ncard + 1 :=
          sup_pair_edgeSet_ncard G huv hGnuv
        have hstep1 : 2 * connCount G < connCount G' :=
          connCount_add_edge_strict_gt G hc huv hGnuv
        have hstep1_scaled : connCount G * 2 ^ G'.edgeSet.ncard < connCount G' * 2 ^ G.edgeSet.ncard := by
          rw [hG'_edges, pow_succ]
          nlinarith [Nat.two_pow_pos G.edgeSet.ncard]
        by_cases hEq : G' = H
        · subst hEq; exact hstep1_scaled
        · have hG'_lt : G' < H := lt_of_le_of_ne hG'_le hEq
          have hG'_conn : G'.Connected := hc.mono le_sup_left
          have hdiff_lt : (H.edgeSet \ G'.edgeSet).ncard < k := by
            rw [← hk]
            refine Set.ncard_lt_ncard ⟨fun x hx => ⟨hx.1, fun hg => hx.2 (edgeSet_mono le_sup_left hg)⟩,
              fun hsub => ?_⟩ (Set.toFinite _)
            have he' : s(u, v) ∈ H.edgeSet \ G'.edgeSet := hsub he_mem
            have hg' : s(u, v) ∈ G'.edgeSet :=
              edgeSet_mono le_sup_right ((fromEdgeSet_pair_edgeSet huv).symm ▸ Set.mem_singleton _)
            exact he'.2 hg'
          have hstep2 := ih (H.edgeSet \ G'.edgeSet).ncard hdiff_lt G' hG'_conn hG'_le rfl hG'_lt
          have hposG : 0 < 2 ^ G.edgeSet.ncard := Nat.two_pow_pos _
          have hposH : 0 < 2 ^ H.edgeSet.ncard := Nat.two_pow_pos _
          have h1 : connCount G * 2 ^ G'.edgeSet.ncard * 2 ^ H.edgeSet.ncard <
              connCount G' * 2 ^ G.edgeSet.ncard * 2 ^ H.edgeSet.ncard :=
            Nat.mul_lt_mul_of_pos_right hstep1_scaled hposH
          have h2 : connCount G' * 2 ^ H.edgeSet.ncard * 2 ^ G.edgeSet.ncard <
              connCount H * 2 ^ G'.edgeSet.ncard * 2 ^ G.edgeSet.ncard :=
            Nat.mul_lt_mul_of_pos_right hstep2 hposG
          have h3 : connCount G * 2 ^ H.edgeSet.ncard * 2 ^ G'.edgeSet.ncard <
              connCount H * 2 ^ G.edgeSet.ncard * 2 ^ G'.edgeSet.ncard := by linarith
          exact Nat.lt_of_mul_lt_mul_right h3
  exact hsub_ne _ G hconn hGH.le rfl hGH

/-- No two comparable graphs `G < H` on `Fin n` can both be half-connected. -/
theorem half_antichain {n : ℕ} {G H : SimpleGraph (Fin n)} (hGH : G < H) :
    ¬ (IsHalfConnected G ∧ IsHalfConnected H) := by
  rintro ⟨hG, hH⟩
  have hGc : G.Connected := half_connected_is_connected hG
  have hmono := rel_strict_mono hGc hGH
  rw [connCount_eq_connectingCount, connCount_eq_connectingCount] at hmono
  unfold IsHalfConnected at hG hH
  have hG2 : 2 * connectingCount G = 2 ^ G.edgeSet.ncard := hG
  have hH2 : 2 * connectingCount H = 2 ^ H.edgeSet.ncard := hH
  nlinarith
where
  half_connected_is_connected {n : ℕ} {G : SimpleGraph (Fin n)}
      (hG : IsHalfConnected G) : G.Connected := by
    by_contra hnc
    have hc0 : connectingCount G = 0 := by
      unfold connectingCount
      rw [Set.ncard_eq_zero]
      ext F
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hFG hFc
      exact hnc (hFc.mono hFG)
    unfold IsHalfConnected at hG
    rw [hc0, mul_zero] at hG
    exact (Nat.two_pow_pos G.edgeSet.ncard).ne hG

/-- Adding any non-edge to a half-connected graph strictly pushes
reliability above `1/2`. -/
theorem half_add_edge_gt_half {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsHalfConnected G) {u v : Fin n} (huv : u ≠ v) (hnuv : ¬ G.Adj u v) :
    2 ^ (G ⊔ Join.link u v).edgeSet.ncard < 2 * connectingCount (G ⊔ Join.link u v) := by
  have hlink : Join.link u v = SimpleGraph.fromEdgeSet {s(u, v)} := by
    ext x y
    simp only [Join.link, fromRel_adj, fromEdgeSet_pair_adj huv, ne_eq]
    constructor
    · rintro ⟨_, h⟩; tauto
    · intro h
      refine ⟨?_, by tauto⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact huv; exact huv.symm]
  have hGc : G.Connected := by
    by_contra hnc
    have hc0 : connectingCount G = 0 := by
      unfold connectingCount
      rw [Set.ncard_eq_zero]
      ext F
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hFG hFc; exact hnc (hFc.mono hFG)
    unfold IsHalfConnected at hG; rw [hc0, mul_zero] at hG
    exact (Nat.two_pow_pos G.edgeSet.ncard).ne hG
  have hstrict := connCount_add_edge_strict_gt G hGc huv hnuv
  rw [← hlink, connCount_eq_connectingCount, connCount_eq_connectingCount] at hstrict
  have hedge : (G ⊔ Join.link u v).edgeSet.ncard = G.edgeSet.ncard + 1 := by
    rw [hlink]; exact sup_pair_edgeSet_ncard G huv hnuv
  unfold IsHalfConnected at hG
  rw [hedge, pow_succ']
  omega

/-- Deleting any edge from a half-connected graph (`n ≥ 3`) strictly lowers
reliability below `1/2`. -/
theorem half_del_edge_lt_half {n : ℕ} {G : SimpleGraph (Fin n)} (hn : 3 ≤ n)
    (hG : IsHalfConnected G) {u v : Fin n} (huv : G.Adj u v) :
    2 * connectingCount (G.deleteEdges {s(u, v)}) <
      2 ^ (G.deleteEdges {s(u, v)}).edgeSet.ncard := by
  let G' := G.deleteEdges {s(u, v)}
  have hG'c : G'.Connected := half_no_bridge hn hG huv
  have hlt : G' < G := by
    refine lt_of_le_of_ne (G.deleteEdges_le {s(u, v)}) ?_
    intro heq
    have hmem : s(u, v) ∈ G.edgeSet := (mem_edgeSet _).mpr huv
    have hnot : s(u, v) ∉ G'.edgeSet := by
      rw [edgeSet_deleteEdges]; exact Set.notMem_sdiff_of_mem (Set.mem_singleton _)
    exact hnot (heq ▸ hmem)
  have hmono := rel_strict_mono hG'c hlt
  rw [connCount_eq_connectingCount, connCount_eq_connectingCount] at hmono
  unfold IsHalfConnected at hG
  have hpos : 0 < 2 ^ G.edgeSet.ncard := Nat.two_pow_pos _
  nlinarith

/-- If a connected graph `G` has reliability strictly above `1/2`, then every
supergraph `H ≥ G` also has reliability strictly above `1/2` (and is not half-connected). -/
theorem supergraph_gt_half_not_half {n : ℕ} {G H : SimpleGraph (Fin n)}
    (hGc : G.Connected) (hgt : 2 ^ G.edgeSet.ncard < 2 * connectingCount G)
    (hGH : G ≤ H) :
    2 ^ H.edgeSet.ncard < 2 * connectingCount H ∧ ¬ IsHalfConnected H := by
  by_cases hEq : G = H
  · subst hEq
    exact ⟨hgt, fun h => by unfold IsHalfConnected at h; omega⟩
  · have hstrict := rel_strict_mono hGc (lt_of_le_of_ne hGH hEq)
    rw [connCount_eq_connectingCount, connCount_eq_connectingCount] at hstrict
    have hpos : 0 < 2 ^ G.edgeSet.ncard := Nat.two_pow_pos _
    have hHgt : 2 ^ H.edgeSet.ncard < 2 * connectingCount H := by nlinarith
    exact ⟨hHgt, fun h => by unfold IsHalfConnected at h; omega⟩

/-- If `H` has reliability strictly below `1/2`, then every connected spanning
subgraph `G ≤ H` also has reliability strictly below `1/2` (and is not half-connected). -/
theorem subgraph_lt_half_not_half {n : ℕ} {G H : SimpleGraph (Fin n)}
    (hGc : G.Connected) (hlt : 2 * connectingCount H < 2 ^ H.edgeSet.ncard)
    (hGH : G ≤ H) :
    2 * connectingCount G < 2 ^ G.edgeSet.ncard ∧ ¬ IsHalfConnected G := by
  by_cases hEq : G = H
  · subst hEq
    exact ⟨hlt, fun h => by unfold IsHalfConnected at h; omega⟩
  · have hstrict := rel_strict_mono hGc (lt_of_le_of_ne hGH hEq)
    rw [connCount_eq_connectingCount, connCount_eq_connectingCount] at hstrict
    have hpos : 0 < 2 ^ H.edgeSet.ncard := Nat.two_pow_pos _
    have hGlt : 2 * connectingCount G < 2 ^ G.edgeSet.ncard := by nlinarith
    exact ⟨hGlt, fun h => by unfold IsHalfConnected at h; omega⟩

#print axioms connCount_add_edge_strict_gt
#print axioms rel_strict_mono
#print axioms half_antichain
#print axioms half_add_edge_gt_half
#print axioms half_del_edge_lt_half
#print axioms supergraph_gt_half_not_half
#print axioms subgraph_lt_half_not_half
end OMA.S_half_connected_spanning_subgraphs.Monotonicity
