import EdgeTransitiveAndSmallOrders
import CartesianProductBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Sharp universal edge-count lower bound `|E(G)| ≥ 2n - 2` (`n ≥ 4`), exact
classifications of `2`-degenerate, average-degree-`≤ 3`, and subcubic graphs,
nonempty `3`-core structure theorem, universal mod-4 exclusion of all wheels
`W_k = K_1 ∨ C_k` (`k ≥ 3`), and exact classifications of fans, prisms, and
Möbius ladders.

Main results:
* `connected_edge_card_ge`: every connected graph on `Fin n` has at least `n - 1` edges.
* `edge_le_2n_sub_3_rel_lt_half` and `half_edge_card_ge_two_n_sub_two`: every graph on
  `n ≥ 4` vertices with `|E(G)| ≤ 2n - 3` has `2 * connectingCount G < 2 ^ |E(G)|`;
  hence every half-connected graph of order `n ≥ 4` satisfies `|E(G)| ≥ 2n - 2`.
* `two_degenerate_half_iff`, `avg_deg_le_three_half_iff`, `max_deg_le_three_half_iff`:
  complete classifications (`K_2` and `K_3` are the unique half-connected graphs in each
  class, sharpening earlier upper bounds `n < 240`, `n ≤ 80`, `n < 32` to exact `n ≤ 3`).
* `fanGraph_half_iff`, `prismGraph_not_half`, `mobiusLadder_not_half`: exact exclusion of
  all fans `F_k = K_1 ∨ P_k` (`k ∉ {1, 2}`), prisms `C_k □ K_2` (`k ≥ 3`), and Möbius
  ladders `M_{2k}` (`k ≥ 3`).
* `half_has_three_core`: every half-connected graph of order `n ≥ 4` contains an induced
  `3`-core `S` with `4 ≤ |S|`, `δ(G[S]) ≥ 3`, `|E(G[S])| ≥ 2|S| - 2`, and
  `2 ^ |E(G[S])| ≤ 2 * connCount (G[S])`.
* `cycleGraph_connCount`, `wheelGraph_v2_one`, `wheelGraph_not_half`: exact count
  `connectingCount C_k = k + 1`, exact valuation `v_2(C(W_k)) = 1`, and
  `¬ IsHalfConnected W_k` for every wheel `W_k = K_1 ∨ C_k` (`k ≥ 3`). -/
namespace OMA.S_half_connected_spanning_subgraphs.SparseEdgeAndWheels
open SimpleGraph Finset Degenerate Structure Monotonicity BipartiteApex
  EdgeConnectivity EdgeTransitiveSmall CartesianProduct Colors Stars Joins
open scoped Classical

/-! ### Part 1: Universal sharp edge lower bound `|E(G)| ≥ 2n - 2` (`n ≥ 4`) -/

private lemma deleteEdge_walk_dichotomy {n : ℕ} {F : SimpleGraph (Fin n)}
    {u v : Fin n} :
    ∀ {a b : Fin n}, F.Walk a b →
      (F.deleteEdges {s(u, v)}).Reachable a b ∨
        (((F.deleteEdges {s(u, v)}).Reachable a u ∨ (F.deleteEdges {s(u, v)}).Reachable a v) ∧
         ((F.deleteEdges {s(u, v)}).Reachable b u ∨ (F.deleteEdges {s(u, v)}).Reachable b v)) := by
  intro a b w
  induction w with
  | nil => exact Or.inl (Reachable.refl _)
  | @cons a c b hac w' ih =>
    by_cases he : s(a, c) = s(u, v)
    · have ha : a = u ∨ a = v := by
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
      have hc : c = u ∨ c = v := by
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
      have hauv : (F.deleteEdges {s(u, v)}).Reachable a u ∨
          (F.deleteEdges {s(u, v)}).Reachable a v := by
        rcases ha with rfl | rfl
        · exact Or.inl (Reachable.refl _)
        · exact Or.inr (Reachable.refl _)
      right
      refine ⟨hauv, ?_⟩
      rcases ih with hcb | ⟨_, hbuv⟩
      · rcases hc with rfl | rfl
        · exact Or.inl hcb.symm
        · exact Or.inr hcb.symm
      · exact hbuv
    · have hadj : (F.deleteEdges {s(u, v)}).Adj a c := by
        rw [deleteEdges_adj]; exact ⟨hac, by simpa using he⟩
      rcases ih with hcb | ⟨hcuv, hbuv⟩
      · exact Or.inl (hadj.reachable.trans hcb)
      · right
        refine ⟨?_, hbuv⟩
        rcases hcuv with hcu | hcv
        · exact Or.inl (hadj.reachable.trans hcu)
        · exact Or.inr (hadj.reachable.trans hcv)

private lemma comp_card_deleteEdge_le {n : ℕ} (F : SimpleGraph (Fin n)) (u v : Fin n) :
    Fintype.card (F.deleteEdges {s(u, v)}).ConnectedComponent ≤
      Fintype.card F.ConnectedComponent + 1 := by
  let F' := F.deleteEdges {s(u, v)}
  let f : F'.ConnectedComponent → F.ConnectedComponent :=
    ConnectedComponent.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le {s(u, v)}))
  let cu : F'.ConnectedComponent := F'.connectedComponentMk u
  let cv : F'.ConnectedComponent := F'.connectedComponentMk v
  have hinj : ∀ x ∈ (univ : Finset F'.ConnectedComponent).erase cv,
      ∀ y ∈ (univ : Finset F'.ConnectedComponent).erase cv,
      f x = f y → x = y := by
    intro x hx y hy hxy
    have hxne : x ≠ cv := (mem_erase.mp hx).1
    have hyne : y ≠ cv := (mem_erase.mp hy).1
    obtain ⟨a, rfl⟩ := x.exists_rep
    obtain ⟨b, rfl⟩ := y.exists_rep
    have hreach : F.Reachable a b := ConnectedComponent.eq.mp hxy
    obtain ⟨w⟩ := hreach
    rcases deleteEdge_walk_dichotomy (u := u) (v := v) w with hab' | ⟨hauv, hbuv⟩
    · exact ConnectedComponent.eq.mpr hab'
    · have hau : F'.Reachable a u := by
        rcases hauv with h | h
        · exact h
        · exact (hxne (ConnectedComponent.eq.mpr h)).elim
      have hbu : F'.Reachable b u := by
        rcases hbuv with h | h
        · exact h
        · exact (hyne (ConnectedComponent.eq.mpr h)).elim
      exact ConnectedComponent.eq.mpr (hau.trans hbu.symm)
  have hle : ((univ : Finset F'.ConnectedComponent).erase cv).card ≤
      (univ : Finset F.ConnectedComponent).card := by
    calc
      ((univ : Finset F'.ConnectedComponent).erase cv).card
          = (((univ : Finset F'.ConnectedComponent).erase cv).image f).card :=
            (Finset.card_image_of_injOn (fun x hx y hy h => hinj x hx y hy h)).symm
      _ ≤ (univ : Finset F.ConnectedComponent).card := Finset.card_le_univ _
  rw [Finset.card_erase_of_mem (mem_univ cv), Finset.card_univ, Finset.card_univ] at hle
  dsimp only [F'] at hle
  omega

private lemma order_le_comp_add_edges {n : ℕ} (F : SimpleGraph (Fin n)) :
    n ≤ Fintype.card F.ConnectedComponent + F.edgeSet.ncard := by
  induction hm : F.edgeSet.ncard generalizing F with
  | zero =>
    have he : F.edgeSet = ∅ := (Set.ncard_eq_zero (hs := Set.toFinite _)).mp hm
    have hbot : F = ⊥ := by
      ext u v
      simp only [bot_adj, iff_false]
      intro huv
      have : s(u, v) ∈ F.edgeSet := (mem_edgeSet F).mpr huv
      rw [he] at this
      exact this
    subst hbot
    have hinj : Function.Injective (⊥ : SimpleGraph (Fin n)).connectedComponentMk := by
      intro a b hab
      obtain ⟨w⟩ := ConnectedComponent.eq.mp hab
      cases w with
      | nil => rfl
      | cons h _ => exact h.elim
    have hcard : Fintype.card (Fin n) ≤ Fintype.card (⊥ : SimpleGraph (Fin n)).ConnectedComponent :=
      Fintype.card_le_of_injective _ hinj
    simpa using hcard
  | succ m ih =>
    have hne : F.edgeSet.Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by omega)
    obtain ⟨e, he⟩ := hne
    induction e using Sym2.inductionOn with
    | _ u v =>
      let F' := F.deleteEdges {s(u, v)}
      have hF'_edges : F'.edgeSet = F.edgeSet \ {s(u, v)} := by
        ext e'
        simp [F', SimpleGraph.edgeSet_deleteEdges]
      have hF'_card : F'.edgeSet.ncard = m := by
        rw [hF'_edges, Set.ncard_sdiff_singleton_of_mem he, hm]
        omega
      have hih := ih F' hF'_card
      have hcomp := comp_card_deleteEdge_le F u v
      change Fintype.card F'.ConnectedComponent ≤ Fintype.card F.ConnectedComponent + 1 at hcomp
      omega

/-- Every connected graph on `Fin n` has at least `n - 1` edges. -/
theorem connected_edge_card_ge {n : ℕ} {F : SimpleGraph (Fin n)} (hconn : F.Connected) :
    n - 1 ≤ F.edgeSet.ncard := by
  have hle := order_le_comp_add_edges F
  have h1 : Fintype.card F.ConnectedComponent = 1 := by
    obtain ⟨v0⟩ := hconn.nonempty
    refine Fintype.card_eq_one_iff.mpr ⟨F.connectedComponentMk v0, fun x => ?_⟩
    obtain ⟨a, rfl⟩ := x.exists_rep
    exact ConnectedComponent.eq.mpr (hconn a v0)
  omega

private def edgeDiff {n : ℕ} (G F : SimpleGraph (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ ¬ F.Adj u v
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun hf => h.2 hf.symm⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

private lemma edgeDiff_le {n : ℕ} (G F : SimpleGraph (Fin n)) : edgeDiff G F ≤ G :=
  fun _ _ h => h.1

private lemma edgeDiff_edgeDiff {n : ℕ} {G F : SimpleGraph (Fin n)} (hFG : F ≤ G) :
    edgeDiff G (edgeDiff G F) = F := by
  ext u v
  simp only [edgeDiff]
  constructor
  · rintro ⟨_, hnot⟩; by_contra hnf; exact hnot ⟨‹G.Adj u v›, hnf⟩
  · intro hf; exact ⟨hFG hf, fun h => h.2 hf⟩

private lemma edgeDiff_edgeSet_ncard {n : ℕ} {G F : SimpleGraph (Fin n)} (hFG : F ≤ G) :
    (edgeDiff G F).edgeSet.ncard + F.edgeSet.ncard = G.edgeSet.ncard := by
  have hsub : F.edgeSet ⊆ G.edgeSet := SimpleGraph.edgeSet_mono hFG
  have heq : (edgeDiff G F).edgeSet = G.edgeSet \ F.edgeSet := by
    ext e
    induction e using Sym2.inductionOn with
    | _ u v => simp [edgeDiff, mem_edgeSet]
  have hdisj : Disjoint (G.edgeSet \ F.edgeSet) F.edgeSet := Set.disjoint_sdiff_left
  have hunion : (G.edgeSet \ F.edgeSet) ∪ F.edgeSet = G.edgeSet := by
    ext e; simp only [Set.mem_union, Set.mem_sdiff]; exact ⟨fun h => h.elim And.left (fun hf => hsub hf), fun he => by by_cases hf : e ∈ F.edgeSet <;> tauto⟩
  rw [heq, ← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion]

/-- Universal sharp edge-count obstruction: every graph on `n ≥ 4` vertices with
at most `2n - 3` edges has strictly fewer than half its spanning subgraphs connected. -/
theorem edge_le_2n_sub_3_rel_lt_half {n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 4 ≤ n) (he : G.edgeSet.ncard ≤ 2 * n - 3) :
    2 * connectingCount G < 2 ^ G.edgeSet.ncard := by
  by_cases hlt : G.edgeSet.ncard < n - 1
  · have h0 : connectingCount G = 0 := by
      unfold connectingCount
      have hempty : {F : SimpleGraph (Fin n) | F ≤ G ∧ F.Connected} = ∅ := by
        ext F
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hFG hFc
        have hge := connected_edge_card_ge hFc
        have hle : F.edgeSet.ncard ≤ G.edgeSet.ncard :=
          Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hFG) (Set.toFinite _)
        omega
      rw [hempty, Set.ncard_empty]
    rw [h0, mul_zero]
    exact Nat.two_pow_pos _
  · let Conn : Set (SimpleGraph (Fin n)) := {F | F ≤ G ∧ F.Connected}
    let Disc : Set (SimpleGraph (Fin n)) := {F | F ≤ G ∧ ¬ F.Connected}
    have hdisj : Disjoint Conn Disc := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
    have hunion : Conn ∪ Disc = {F : SimpleGraph (Fin n) | F ≤ G} := by
      ext F
      simp only [Conn, Disc, Set.mem_union, Set.mem_ofPred_eq]
      tauto
    have hsum : Conn.ncard + Disc.ncard = 2 ^ G.edgeSet.ncard := by
      rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion,
        all_subgraphs_card G]
    have himg_sub : (edgeDiff G '' Conn) ⊆ Disc := by
      rintro _ ⟨F, ⟨hFG, hFc⟩, rfl⟩
      refine ⟨edgeDiff_le G F, fun hDc => ?_⟩
      have h1 := connected_edge_card_ge hFc
      have h2 := connected_edge_card_ge hDc
      have h3 := edgeDiff_edgeSet_ncard hFG
      omega
    have himg_card : (edgeDiff G '' Conn).ncard = Conn.ncard := by
      refine Set.InjOn.ncard_image ?_
      intro F₁ hF₁ F₂ hF₂ hEq
      have := congrArg (edgeDiff G) hEq
      rwa [edgeDiff_edgeDiff hF₁.1, edgeDiff_edgeDiff hF₂.1] at this
    have hex_witness : ∃ F₀ ∈ Disc, F₀ ∉ edgeDiff G '' Conn := by
      by_cases h24 : G.edgeSet.ncard ≤ 2 * n - 4
      · have hcard_fin : n - 2 ≤ G.edgeSet.toFinset.card := by
          rw [← Set.ncard_eq_toFinset_card']; omega
        obtain ⟨E₀, hE₀sub, hE₀card⟩ := Finset.exists_subset_card_eq hcard_fin
        let F₀ : SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet (E₀ : Set (Sym2 (Fin n)))
        have hF₀_edges : F₀.edgeSet = (E₀ : Set (Sym2 (Fin n))) := by
          rw [SimpleGraph.edgeSet_fromEdgeSet]
          ext e
          simp only [Set.mem_sdiff, Finset.mem_coe, and_iff_left_iff_imp]
          intro he₀
          have heG : e ∈ G.edgeSet := (Set.mem_toFinset.mp (hE₀sub he₀))
          exact G.not_isDiag_of_mem_edgeSet heG
        have hF₀_le : F₀ ≤ G := by
          intro u v huv
          have he₀ : s(u, v) ∈ F₀.edgeSet := (mem_edgeSet F₀).mpr huv
          rw [hF₀_edges] at he₀
          exact (mem_edgeSet G).mp (Set.mem_toFinset.mp (hE₀sub he₀))
        have hF₀_card : F₀.edgeSet.ncard = n - 2 := by
          rw [hF₀_edges, Set.ncard_coe_finset, hE₀card]
        have hF₀_disc : ¬ F₀.Connected := fun hc => by
          have := connected_edge_card_ge hc; omega
        have hD₀_disc : ¬ (edgeDiff G F₀).Connected := fun hc => by
          have h1 := connected_edge_card_ge hc
          have h2 := edgeDiff_edgeSet_ncard hF₀_le
          omega
        refine ⟨F₀, ⟨hF₀_le, hF₀_disc⟩, ?_⟩
        rintro ⟨F, ⟨hFG, hFc⟩, hEq⟩
        have hFeq : F = edgeDiff G F₀ := by
          rw [← hEq, edgeDiff_edgeDiff hFG]
        exact hD₀_disc (hFeq ▸ hFc)
      · have hm_eq : G.edgeSet.ncard = 2 * n - 3 := by omega
        have hsum_deg : ∑ v : Fin n, G.degree v = 2 * G.edgeSet.ncard := by
          have h := G.sum_degrees_eq_twice_card_edges
          rw [edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h
          exact h
        have hex_v : ∃ v : Fin n, G.degree v < n - 1 := by
          by_contra hall
          push Not at hall
          have hge : n * (n - 1) ≤ ∑ v : Fin n, G.degree v := by
            calc
              n * (n - 1) = ∑ _v : Fin n, (n - 1) := by
                rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
              _ ≤ ∑ v : Fin n, G.degree v := Finset.sum_le_sum (fun v _ => hall v)
          rw [hsum_deg, hm_eq] at hge
          have hquad : 2 * (2 * n - 3) < n * (n - 1) := by
            rcases (show n = 4 ∨ 5 ≤ n by omega) with rfl | hn5
            · decide
            · have h5 : 5 * (n - 1) ≤ n * (n - 1) := Nat.mul_le_mul_right (n - 1) hn5
              omega
          omega
        obtain ⟨v, hdv⟩ := hex_v
        let F₀ : SimpleGraph (Fin n) :=
          { Adj := fun x y => G.Adj x y ∧ x ≠ v ∧ y ≠ v
            symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
            loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩ }
        have hF₀_le : F₀ ≤ G := fun _ _ h => h.1
        have hF₀_disc : ¬ F₀.Connected := by
          intro hc
          obtain ⟨w, hwv⟩ : ∃ w : Fin n, w ≠ v := by
            by_cases h0 : v = ⟨0, by omega⟩
            · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
            · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
          obtain ⟨p⟩ := hc v w
          cases p with
          | nil => exact hwv rfl
          | cons hadj _ => exact hadj.2.1 rfl
        have hD₀_card : (edgeDiff G F₀).edgeSet.ncard = G.degree v := by
          rw [Set.ncard_eq_toFinset_card', ← card_neighborFinset_eq_degree]
          symm
          refine Finset.card_bij (fun u _ => s(v, u)) ?_ ?_ ?_
          · intro u hu
            have huv : G.Adj v u := (mem_neighborFinset G v u).mp hu
            rw [Set.mem_toFinset, mem_edgeSet]
            exact ⟨huv, fun h => h.2.1 rfl⟩
          · intro u₁ hu₁ u₂ _ hEq
            rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨_, h2⟩
            · exact h
            · exact (((mem_neighborFinset G v u₁).mp hu₁).ne.symm h2).elim
          · intro e he
            rw [Set.mem_toFinset] at he
            induction e using Sym2.inductionOn with
            | _ x y =>
              have hxy : G.Adj x y ∧ ¬ (G.Adj x y ∧ x ≠ v ∧ y ≠ v) := (mem_edgeSet _).mp he
              have hvxy : x = v ∨ y = v := by tauto
              rcases hvxy with rfl | rfl
              · exact ⟨y, (mem_neighborFinset G x y).mpr hxy.1, rfl⟩
              · exact ⟨x, (mem_neighborFinset G y x).mpr hxy.1.symm, Sym2.eq_swap⟩
        have hD₀_disc : ¬ (edgeDiff G F₀).Connected := fun hc => by
          have := connected_edge_card_ge hc; omega
        refine ⟨F₀, ⟨hF₀_le, hF₀_disc⟩, ?_⟩
        rintro ⟨F, ⟨hFG, hFc⟩, hEq⟩
        have hFeq : F = edgeDiff G F₀ := by
          rw [← hEq, edgeDiff_edgeDiff hFG]
        exact hD₀_disc (hFeq ▸ hFc)
    obtain ⟨F₀, hF₀D, hF₀not⟩ := hex_witness
    have hlt_card : (edgeDiff G '' Conn).ncard < Disc.ncard :=
      Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨himg_sub, fun heq => hF₀not (heq ▸ hF₀D)⟩)
        (Set.toFinite _)
    rw [himg_card] at hlt_card
    change 2 * Conn.ncard < 2 ^ G.edgeSet.ncard
    omega

/-- Every half-connected graph of order `n ≥ 4` has at least `2n - 2` edges. -/
theorem half_edge_card_ge_two_n_sub_two {n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 4 ≤ n) (hhalf : IsHalfConnected G) :
    2 * n - 2 ≤ G.edgeSet.ncard := by
  by_contra hlt
  have hstrict := edge_le_2n_sub_3_rel_lt_half (G := G) hn (by omega)
  unfold IsHalfConnected at hhalf
  omega

/-! ### Part 2: Exact classifications of `2`-degenerate, `d_avg ≤ 3`, and subcubic graphs -/

private lemma two_degenerate_edge_subset {n : ℕ} {G : SimpleGraph (Fin n)}
    (hd : IsDegenerate G 2) :
    ∀ S : Finset (Fin n), 2 ≤ S.card →
      {e ∈ G.edgeSet | ∀ u ∈ e, u ∈ S}.ncard ≤ 2 * S.card - 3 := by
  intro S
  induction hk : S.card using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    intro hk2
    by_cases h2 : k = 2
    · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp (hk.trans h2)
      have hsub : {e ∈ G.edgeSet | ∀ u ∈ e, u ∈ ({a, b} : Finset (Fin n))} ⊆ {s(a, b)} := by
        intro e he
        induction e using Sym2.inductionOn with
        | _ x y =>
          have hxy : G.Adj x y := (mem_edgeSet G).mp he.1
          have hx := he.2 x (Sym2.mem_mk_left x y)
          have hy := he.2 y (Sym2.mem_mk_right x y)
          simp only [mem_insert, mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact (hxy.ne rfl).elim
          · exact Set.mem_singleton _
          · exact Set.mem_singleton_iff.mpr Sym2.eq_swap
          · exact (hxy.ne rfl).elim
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_singleton] at hle
      omega
    · have hk3 : 3 ≤ k := by omega
      obtain ⟨v, hvS, hdegv⟩ := hd S (Finset.card_pos.mp (by omega))
      let S' := S.erase v
      have hS'card : S'.card = k - 1 := by rw [Finset.card_erase_of_mem hvS, hk]
      have hih := ih (k - 1) (by omega) S' hS'card (by omega)
      let Inc : Set (Sym2 (Fin n)) := {e ∈ G.edgeSet | v ∈ e ∧ ∀ u ∈ e, u ∈ S}
      let Old : Set (Sym2 (Fin n)) := {e ∈ G.edgeSet | ∀ u ∈ e, u ∈ S'}
      have hcov : {e ∈ G.edgeSet | ∀ u ∈ e, u ∈ S} ⊆ Old ∪ Inc := by
        intro e ⟨heG, heS⟩
        by_cases hv : v ∈ e
        · exact Or.inr ⟨heG, hv, heS⟩
        · exact Or.inl ⟨heG, fun u hu => mem_erase.mpr ⟨fun huv => hv (huv ▸ hu), heS u hu⟩⟩
      have hInc_le : Inc.ncard ≤ (S.filter (G.Adj v)).card := by
        have hsub_img : Inc ⊆ (fun u => s(v, u)) '' ((S.filter (G.Adj v) : Finset (Fin n)) : Set (Fin n)) := by
          intro e ⟨heG, hve, heS⟩
          induction e using Sym2.inductionOn with
          | _ x y =>
            have hxy : G.Adj x y := (mem_edgeSet G).mp heG
            rcases Sym2.mem_iff.mp hve with rfl | rfl
            · exact ⟨y, mem_filter.mpr ⟨heS y (Sym2.mem_mk_right _ _), hxy⟩, rfl⟩
            · exact ⟨x, mem_filter.mpr ⟨heS x (Sym2.mem_mk_left _ _), hxy.symm⟩, Sym2.eq_swap⟩
        calc
          Inc.ncard ≤ ((fun u => s(v, u)) '' ((S.filter (G.Adj v) : Finset (Fin n)) : Set (Fin n))).ncard :=
            Set.ncard_le_ncard hsub_img (Set.toFinite _)
          _ ≤ ((S.filter (G.Adj v) : Finset (Fin n)) : Set (Fin n)).ncard :=
            Set.ncard_image_le (Set.toFinite _)
          _ = (S.filter (G.Adj v)).card := Set.ncard_coe_finset _
      have htot := (Set.ncard_le_ncard hcov (Set.toFinite _)).trans (Set.ncard_union_le Old Inc)
      dsimp only [Old] at htot
      omega

/-- Every `2`-degenerate graph on `n ≥ 2` vertices has at most `2n - 3` edges. -/
theorem two_degenerate_edge_le {n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 2 ≤ n) (hd : IsDegenerate G 2) : G.edgeSet.ncard ≤ 2 * n - 3 := by
  have h := two_degenerate_edge_subset hd univ (by simpa using hn)
  have heq : {e ∈ G.edgeSet | ∀ u ∈ e, u ∈ (univ : Finset (Fin n))} = G.edgeSet := by
    ext e; simp
  rw [heq, card_univ, Fintype.card_fin] at h
  exact h

/-- Every `2`-degenerate graph on `n ≥ 4` vertices has reliability strictly below `1/2`. -/
theorem two_degenerate_rel_lt_half {n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 4 ≤ n) (hd : IsDegenerate G 2) :
    2 * connectingCount G < 2 ^ G.edgeSet.ncard :=
  edge_le_2n_sub_3_rel_lt_half hn (two_degenerate_edge_le (by omega) hd)

/-- Complete classification of half-connected `2`-degenerate graphs (including all
outerplanar, series-parallel / `K_4`-minor-free, and `2`-tree graphs): `K_2` and `K_3`
are the unique examples. -/
theorem two_degenerate_half_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    (hd : IsDegenerate G 2) :
    IsHalfConnected G ↔ (n = 2 ∧ G = ⊤) ∨ (n = 3 ∧ G = ⊤) := by
  constructor
  · intro hhalf
    have h2 := half_connected_two_le_order hhalf
    by_cases h4 : 4 ≤ n
    · have := two_degenerate_rel_lt_half h4 hd
      unfold IsHalfConnected at hhalf; omega
    · rcases (show n = 2 ∨ n = 3 by omega) with rfl | rfl
      · exact Or.inl ⟨rfl, (half_order_two_iff G).mp hhalf⟩
      · exact Or.inr ⟨rfl, (half_order_three_iff G).mp hhalf⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact (half_order_two_iff ⊤).mpr rfl
    · exact (half_order_three_iff ⊤).mpr rfl

/-- Complete classification of half-connected graphs with average degree `≤ 3`:
`K_2` and `K_3` are the unique examples. -/
theorem avg_deg_le_three_half_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    (havg : 2 * G.edgeSet.ncard ≤ 3 * n) :
    IsHalfConnected G ↔ (n = 2 ∧ G = ⊤) ∨ (n = 3 ∧ G = ⊤) := by
  constructor
  · intro hhalf
    have h2 := half_connected_two_le_order hhalf
    by_cases h6 : 6 ≤ n
    · have he := half_edge_card_ge_two_n_sub_two (by omega) hhalf
      omega
    · rcases (show n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 by omega) with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨rfl, (half_order_two_iff G).mp hhalf⟩
      · exact Or.inr ⟨rfl, (half_order_three_iff G).mp hhalf⟩
      · exact (no_half_order_four G hhalf).elim
      · exact (no_half_order_five G hhalf).elim
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact (half_order_two_iff ⊤).mpr rfl
    · exact (half_order_three_iff ⊤).mpr rfl

/-- Complete classification of subcubic (`Δ(G) ≤ 3`) half-connected graphs:
`K_2` and `K_3` are the unique examples. -/
theorem max_deg_le_three_half_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    (hmax : ∀ v : Fin n, G.degree v ≤ 3) :
    IsHalfConnected G ↔ (n = 2 ∧ G = ⊤) ∨ (n = 3 ∧ G = ⊤) := by
  have havg : 2 * G.edgeSet.ncard ≤ 3 * n := by
    have hsum : ∑ v : Fin n, G.degree v = 2 * G.edgeSet.ncard := by
      have h := G.sum_degrees_eq_twice_card_edges
      rw [edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h
      exact h
    rw [← hsum]
    calc
      ∑ v : Fin n, G.degree v ≤ ∑ _v : Fin n, 3 := Finset.sum_le_sum (fun v _ => hmax v)
      _ = 3 * n := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  exact avg_deg_le_three_half_iff havg

/-! ### Part 3: Fans `F_k`, Prisms `C_k □ K_2`, and Möbius Ladders `M_{2k}` -/

/-- The path graph `P_k` on `Fin k`. -/
def pathGraph (k : ℕ) : SimpleGraph (Fin k) where
  Adj u v := u.val + 1 = v.val ∨ v.val + 1 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

/-- The fan graph `F_k = K_1 ∨ P_k` on `Fin (k + 1)`. -/
def fanGraph (k : ℕ) : SimpleGraph (Fin (k + 1)) :=
  joinInd (pathGraph k) 1

lemma pathGraph_edge_card {k : ℕ} (hk : 1 ≤ k) :
    (pathGraph k).edgeSet.ncard = k - 1 := by
  rw [Set.ncard_eq_toFinset_card']
  have hcard : (univ : Finset (Fin (k - 1))).card = k - 1 := by simp
  rw [← hcard]
  symm
  refine Finset.card_bij
    (fun i _ => s((⟨i.val, by omega⟩ : Fin k), (⟨i.val + 1, by omega⟩ : Fin k))) ?_ ?_ ?_
  · intro i _
    rw [Set.mem_toFinset, mem_edgeSet]
    exact Or.inl rfl
  · intro i₁ _ i₂ _ hEq
    rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext (by simpa using congrArg Fin.val h1)
    · have hv1 := congrArg Fin.val h1
      have hv2 := congrArg Fin.val h2
      dsimp only at hv1 hv2; omega
  · intro e he
    rw [Set.mem_toFinset] at he
    induction e using Sym2.inductionOn with
    | _ u v =>
      have huv : u.val + 1 = v.val ∨ v.val + 1 = u.val := (mem_edgeSet _).mp he
      rcases huv with h | h
      · refine ⟨⟨u.val, by omega⟩, mem_univ _, ?_⟩
        congr 1; exact Fin.ext (by simpa using h)
      · refine ⟨⟨v.val, by omega⟩, mem_univ _, ?_⟩
        rw [Sym2.eq_swap]; congr 1; exact Fin.ext (by simpa using h)

lemma fanGraph_edge_card {k : ℕ} (hk : 1 ≤ k) :
    (fanGraph k).edgeSet.ncard = 2 * k - 1 := by
  unfold fanGraph
  rw [joinInd_edge_card, pathGraph_edge_card hk]
  omega

/-- Every fan `F_k = K_1 ∨ P_k` with `k ≥ 3` has reliability strictly below `1/2`. -/
theorem fanGraph_rel_lt_half {k : ℕ} (hk : 3 ≤ k) :
    2 * connectingCount (fanGraph k) < 2 ^ (fanGraph k).edgeSet.ncard := by
  refine edge_le_2n_sub_3_rel_lt_half (by omega) ?_
  rw [fanGraph_edge_card (by omega)]
  omega

/-- Complete classification of fan graphs: `F_k = K_1 ∨ P_k` is half-connected iff
`k = 1` (`K_2`) or `k = 2` (`K_3`). -/
theorem fanGraph_half_iff (k : ℕ) :
    IsHalfConnected (fanGraph k) ↔ k = 1 ∨ k = 2 := by
  constructor
  · intro hhalf
    have h2 := half_connected_two_le_order hhalf
    by_cases h3 : 3 ≤ k
    · have := fanGraph_rel_lt_half h3
      unfold IsHalfConnected at hhalf; omega
    · omega
  · rintro (rfl | rfl)
    · have heq : fanGraph 1 = ⊤ := by
        ext u v
        simp only [top_adj]
        constructor
        · exact fun h => h.ne
        · intro hne
          have hcard : (fanGraph 1).edgeSet.ncard = 1 := fanGraph_edge_card (by decide)
          have hne_e : (fanGraph 1).edgeSet.Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by omega)
          obtain ⟨e, he⟩ := hne_e
          induction e using Sym2.inductionOn with
          | _ a b =>
            have hab : (fanGraph 1).Adj a b := (mem_edgeSet _).mp he
            fin_cases u <;> fin_cases v <;> fin_cases a <;> fin_cases b <;> first
              | exact hab | exact hab.symm | exact (hab.ne rfl).elim | exact (hne rfl).elim
      rw [heq]
      exact (half_order_two_iff ⊤).mpr rfl
    · have heq : fanGraph 2 = ⊤ := by
        have hcard : (fanGraph 2).edgeSet.ncard = 3 := fanGraph_edge_card (by decide)
        have hsub : (fanGraph 2).edgeSet ⊆ (⊤ : SimpleGraph (Fin 3)).edgeSet :=
          SimpleGraph.edgeSet_mono le_top
        have htop : (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard = 3 := by rw [top_edge_card]
        have heset : (fanGraph 2).edgeSet = (⊤ : SimpleGraph (Fin 3)).edgeSet :=
          Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
        ext u v
        rw [← mem_edgeSet, heset, mem_edgeSet]
      rw [heq]
      exact (half_order_three_iff ⊤).mpr rfl

/-- The cycle graph `C_k` on `Fin k`. -/
def cycleGraph (k : ℕ) : SimpleGraph (Fin k) where
  Adj u v := u ≠ v ∧ ((u.val + 1) % k = v.val ∨ (v.val + 1) % k = u.val)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma cycleGraph_degree {k : ℕ} (hk : 3 ≤ k) (u : Fin k) :
    (cycleGraph k).degree u = 2 := by
  let nxt : Fin k := ⟨(u.val + 1) % k, Nat.mod_lt _ (by omega)⟩
  let prv : Fin k := ⟨(u.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
  have hne : nxt ≠ prv := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only [nxt, prv] at hv
    have hu := u.isLt
    by_cases h0 : u.val = 0
    · rw [h0] at hv
      have h1 : (0 + 1) % k = 1 := Nat.mod_eq_of_lt (by omega)
      have h2 : (0 + k - 1) % k = k - 1 := by
        rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [h1, h2] at hv
      omega
    · by_cases hl : u.val + 1 = k
      · rw [hl, Nat.mod_self] at hv
        have h2 : (u.val + k - 1) % k = u.val - 1 := by
          rw [show u.val + k - 1 = k + (u.val - 1) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)]
        omega
      · have h1 : (u.val + 1) % k = u.val + 1 := Nat.mod_eq_of_lt (by omega)
        have h2 : (u.val + k - 1) % k = u.val - 1 := by
          rw [show u.val + k - 1 = k + (u.val - 1) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)]
        omega
  have hnb : (cycleGraph k).neighborFinset u = {nxt, prv} := by
    ext v
    rw [mem_neighborFinset, mem_insert, mem_singleton]
    have hu := u.isLt
    have hv := v.isLt
    constructor
    · rintro ⟨huv, h1 | h2⟩
      · left; exact Fin.ext h1.symm
      · right
        apply Fin.ext
        dsimp only [prv]
        by_cases hv1 : v.val + 1 = k
        · rw [hv1, Nat.mod_self] at h2
          rw [← h2, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h2
          rw [← h2, show v.val + 1 + k - 1 = k + v.val by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)]
    · rintro (rfl | rfl)
      · refine ⟨?_, Or.inl rfl⟩
        intro heq
        have hval := congrArg Fin.val heq
        dsimp only [nxt] at hval
        by_cases hl : u.val + 1 = k
        · rw [hl, Nat.mod_self] at hval; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
      · refine ⟨?_, Or.inr ?_⟩
        · intro heq
          have hval := congrArg Fin.val heq
          dsimp only [prv] at hval
          by_cases h0 : u.val = 0
          · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)] at hval; omega
          · rw [show u.val + k - 1 = k + (u.val - 1) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega)] at hval; omega
        · dsimp only [prv]
          by_cases h0 : u.val = 0
          · have hm : (k - 1) % k = k - 1 := Nat.mod_eq_of_lt (by omega)
            rw [h0, zero_add, hm, show k - 1 + 1 = k by omega, Nat.mod_self]
          · have hm : (u.val - 1) % k = u.val - 1 := Nat.mod_eq_of_lt (by omega)
            rw [show u.val + k - 1 = k + (u.val - 1) by omega, Nat.add_mod_left,
              hm, show u.val - 1 + 1 = u.val by omega, Nat.mod_eq_of_lt (by omega)]
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_pair hne]

lemma cycleGraph_edge_card {k : ℕ} (hk : 3 ≤ k) :
    (cycleGraph k).edgeSet.ncard = k := by
  have hsum : ∑ u : Fin k, (cycleGraph k).degree u = 2 * (cycleGraph k).edgeSet.ncard := by
    have h := (cycleGraph k).sum_degrees_eq_twice_card_edges
    rw [edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h
    exact h
  have hdeg : ∑ u : Fin k, (cycleGraph k).degree u = 2 * k := by
    rw [Finset.sum_congr rfl (fun u _ => cycleGraph_degree hk u), sum_const,
      card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  omega

/-- The prism graph `C_k □ K_2` on `Fin (k * 2)`. -/
def prismGraph (k : ℕ) : SimpleGraph (Fin (k * 2)) :=
  cartesianProd (cycleGraph k) (⊤ : SimpleGraph (Fin 2))

/-- Every prism `C_k □ K_2` (`k ≥ 3`) is `3`-regular and has reliability strictly `< 1/2`. -/
theorem prismGraph_rel_lt_half {k : ℕ} (hk : 3 ≤ k) :
    2 * connectingCount (prismGraph k) < 2 ^ (prismGraph k).edgeSet.ncard := by
  have hdeg : ∀ v : Fin (k * 2), (prismGraph k).degree v = 3 := by
    intro v
    obtain ⟨⟨u, b⟩, rfl⟩ := finProdFinEquiv.surjective v
    unfold prismGraph
    rw [cartesianProd_degree, cycleGraph_degree hk u, ← card_neighborFinset_eq_degree]
    change 2 + _ = 2 + 1
    congr 1
    rw [Finset.card_eq_one]
    refine ⟨1 - b, ?_⟩
    ext x
    rw [mem_neighborFinset, mem_singleton]
    fin_cases b <;> fin_cases x <;> decide
  have hsum : ∑ v : Fin (k * 2), (prismGraph k).degree v = 2 * (prismGraph k).edgeSet.ncard := by
    have h := (prismGraph k).sum_degrees_eq_twice_card_edges
    rw [edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h
    exact h
  have h3 : ∑ v : Fin (k * 2), (prismGraph k).degree v = 3 * (k * 2) := by
    rw [Finset.sum_congr rfl (fun v _ => hdeg v), sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm]
  exact edge_le_2n_sub_3_rel_lt_half (by omega) (by omega)

/-- No prism graph `C_k □ K_2` (`k ≥ 3`) is half-connected. -/
theorem prismGraph_not_half {k : ℕ} (hk : 3 ≤ k) :
    ¬ IsHalfConnected (prismGraph k) := by
  intro hhalf
  have := prismGraph_rel_lt_half hk
  unfold IsHalfConnected at hhalf; omega

/-- The Möbius ladder `M_{2k}` on `Fin (2 * k)` (`C_{2k}` plus antipodal chords). -/
def mobiusLadder (k : ℕ) : SimpleGraph (Fin (2 * k)) where
  Adj u v := u ≠ v ∧
    ((u.val + 1) % (2 * k) = v.val ∨ (v.val + 1) % (2 * k) = u.val ∨
     (u.val + k) % (2 * k) = v.val)
  symm := ⟨by
    intro u v ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with h1 | h2 | h3
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · right; right
      have hu := u.isLt
      have hv := v.isLt
      by_cases huk : u.val < k
      · have h1 : (u.val + k) % (2 * k) = u.val + k := Nat.mod_eq_of_lt (by omega)
        rw [h1] at h3
        rw [← h3, show u.val + k + k = 2 * k + u.val by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]
      · have h1 : (u.val + k) % (2 * k) = u.val - k := by
          rw [show u.val + k = 2 * k + (u.val - k) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)]
        rw [h1] at h3
        rw [← h3, show u.val - k + k = u.val by omega, Nat.mod_eq_of_lt (by omega)]⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Every Möbius ladder `M_{2k}` (`k ≥ 3`) has maximum degree `≤ 3` and reliability `< 1/2`. -/
theorem mobiusLadder_rel_lt_half {k : ℕ} (hk : 3 ≤ k) :
    2 * connectingCount (mobiusLadder k) < 2 ^ (mobiusLadder k).edgeSet.ncard := by
  have hmax : ∀ u : Fin (2 * k), (mobiusLadder k).degree u ≤ 3 := by
    intro u
    let n1 : Fin (2 * k) := ⟨(u.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
    let n2 : Fin (2 * k) := ⟨(u.val + 2 * k - 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
    let n3 : Fin (2 * k) := ⟨(u.val + k) % (2 * k), Nat.mod_lt _ (by omega)⟩
    have hsub : (mobiusLadder k).neighborFinset u ⊆ {n1, n2, n3} := by
      intro v hv
      have hadj : (mobiusLadder k).Adj u v := (mem_neighborFinset _ _ _).mp hv
      simp only [mem_insert, mem_singleton]
      have hu := u.isLt; have hv' := v.isLt
      rcases hadj.2 with h1 | h2 | h3
      · left; exact Fin.ext h1.symm
      · right; left
        apply Fin.ext; dsimp only [n2]
        by_cases hv1 : v.val + 1 = 2 * k
        · rw [hv1, Nat.mod_self] at h2
          rw [← h2, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h2
          rw [← h2, show v.val + 1 + 2 * k - 1 = 2 * k + v.val by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)]
      · right; right; exact Fin.ext h3.symm
    rw [← card_neighborFinset_eq_degree]
    calc
      ((mobiusLadder k).neighborFinset u).card ≤ ({n1, n2, n3} : Finset (Fin (2 * k))).card :=
        Finset.card_le_card hsub
      _ ≤ ({n2, n3} : Finset (Fin (2 * k))).card + 1 := card_insert_le _ _
      _ ≤ ({n3} : Finset (Fin (2 * k))).card + 1 + 1 := by linarith [card_insert_le n2 ({n3} : Finset _)]
      _ = 3 := by simp
  have hsum : ∑ u : Fin (2 * k), (mobiusLadder k).degree u = 2 * (mobiusLadder k).edgeSet.ncard := by
    have h := (mobiusLadder k).sum_degrees_eq_twice_card_edges
    rw [edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h
    exact h
  have hle : ∑ u : Fin (2 * k), (mobiusLadder k).degree u ≤ 3 * (2 * k) := by
    calc
      ∑ u : Fin (2 * k), (mobiusLadder k).degree u ≤ ∑ _u : Fin (2 * k), 3 :=
        Finset.sum_le_sum (fun u _ => hmax u)
      _ = 3 * (2 * k) := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  exact edge_le_2n_sub_3_rel_lt_half (by omega) (by omega)

/-- No Möbius ladder `M_{2k}` (`k ≥ 3`) is half-connected. -/
theorem mobiusLadder_not_half {k : ℕ} (hk : 3 ≤ k) :
    ¬ IsHalfConnected (mobiusLadder k) := by
  intro hhalf
  have := mobiusLadder_rel_lt_half hk
  unfold IsHalfConnected at hhalf; omega

/-! ### Part 4: Universal `3`-core structure theorem -/

private lemma order_three_rel_le_half (G : SimpleGraph (Fin 3)) :
    2 * connectingCount G ≤ 2 ^ G.edgeSet.ncard := by
  by_cases htop : G = ⊤
  · subst htop
    have hhalf := (half_order_three_iff ⊤).mpr rfl
    unfold IsHalfConnected at hhalf
    omega
  · have hlt_edge : G.edgeSet.ncard < 3 := by
      have hsub : G.edgeSet ⊆ (⊤ : SimpleGraph (Fin 3)).edgeSet := SimpleGraph.edgeSet_mono le_top
      have hne : G.edgeSet ≠ (⊤ : SimpleGraph (Fin 3)).edgeSet := by
        intro heq; apply htop; ext u v; rw [← mem_edgeSet, heq, mem_edgeSet]
      have hlt := Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩) (Set.toFinite _)
      rw [top_edge_card] at hlt
      exact hlt
    by_cases h2 : G.edgeSet.ncard = 2
    · have hcc_le : connectingCount G ≤ 1 := by
        unfold connectingCount
        have hsub : {F : SimpleGraph (Fin 3) | F ≤ G ∧ F.Connected} ⊆ {G} := by
          intro F ⟨hFG, hFc⟩
          have hge := connected_edge_card_ge hFc
          have heset : F.edgeSet = G.edgeSet :=
            Set.eq_of_subset_of_ncard_le (SimpleGraph.edgeSet_mono hFG) (by omega) (Set.toFinite _)
          ext u v; rw [← mem_edgeSet, heset, mem_edgeSet]
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by rw [Set.ncard_singleton])
      rw [h2]; omega
    · have h0 : connectingCount G = 0 := by
        unfold connectingCount
        have hempty : {F : SimpleGraph (Fin 3) | F ≤ G ∧ F.Connected} = ∅ := by
          ext F; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro hFG hFc
          have hge := connected_edge_card_ge hFc
          have hle := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hFG) (Set.toFinite _)
          omega
        rw [hempty, Set.ncard_empty]
      rw [h0, mul_zero]
      exact Nat.zero_le _

private lemma connCount_map_equiv {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (e : V ≃ W) :
    connCount (G.comap e.symm) = connCount G ∧
      (G.comap e.symm).edgeSet.ncard = G.edgeSet.ncard := by
  let H := G.comap e.symm
  constructor
  · unfold connCount
    have hbij : Set.ncard {F : SimpleGraph W | F ≤ H ∧ F.Connected} =
        Set.ncard {F : SimpleGraph V | F ≤ G ∧ F.Connected} := by
      refine Set.ncard_congr (fun F _ => F.comap e) ?_ ?_ ?_
      · rintro F ⟨hFH, hFc⟩
        refine ⟨fun u v huv => by simpa [H] using hFH huv, ?_⟩
        obtain ⟨w0⟩ := hFc.nonempty
        refine (connected_iff_exists_forall_reachable _).mpr ⟨e.symm w0, fun u => ?_⟩
        obtain ⟨p⟩ := hFc w0 (e u)
        exact ⟨(p.map ⟨e.symm, fun h => by simpa using h⟩).copy (by simp) (by simp)⟩
      · intro F₁ _ F₂ _ hEq
        ext w₁ w₂
        have := congrArg (fun M : SimpleGraph V => M.Adj (e.symm w₁) (e.symm w₂)) hEq
        simpa using this
      · rintro K ⟨hKG, hKc⟩
        refine ⟨K.comap e.symm, ⟨fun w₁ w₂ h => hKG h, ?_⟩, ?_⟩
        · obtain ⟨v0⟩ := hKc.nonempty
          refine (connected_iff_exists_forall_reachable _).mpr ⟨e v0, fun w => ?_⟩
          obtain ⟨p⟩ := hKc v0 (e.symm w)
          exact ⟨(p.map ⟨e, fun h => by simpa using h⟩).copy (by simp) (by simp)⟩
        · ext u v; simp
    exact hbij
  · rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
    refine Finset.card_bij (fun s _ => s.map e.symm) ?_ ?_ ?_
    · intro s hs
      rw [Set.mem_toFinset] at hs ⊢
      induction s using Sym2.inductionOn with
      | _ w₁ w₂ => exact (mem_edgeSet G).mpr ((mem_edgeSet H).mp hs)
    · intro s₁ _ s₂ _ hEq
      exact (Sym2.map.injective e.symm.injective) hEq
    · intro s hs
      rw [Set.mem_toFinset] at hs
      induction s using Sym2.inductionOn with
      | _ v₁ v₂ =>
        refine ⟨s(e v₁, e v₂), ?_, by simp⟩
        rw [Set.mem_toFinset, mem_edgeSet]
        simpa [H] using (mem_edgeSet G).mp hs

private lemma edge_card_del_vertex {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    G.edgeSet.ncard = (G.induce ({v}ᶜ : Set (Fin n))).edgeSet.ncard + G.degree v := by
  let E_out : Set (Sym2 (Fin n)) := {e ∈ G.edgeSet | v ∉ e}
  let E_inc : Set (Sym2 (Fin n)) := {e ∈ G.edgeSet | v ∈ e}
  have hdisj : Disjoint E_out E_inc := Set.disjoint_left.mpr fun _ h1 h2 => h1.2 h2.2
  have hunion : E_out ∪ E_inc = G.edgeSet := by
    ext e; simp only [E_out, E_inc, Set.mem_union, Set.mem_ofPred_eq]
    by_cases hv : v ∈ e <;> tauto
  have h_out : E_out.ncard = (G.induce ({v}ᶜ : Set (Fin n))).edgeSet.ncard := by
    symm
    refine Set.ncard_congr (fun e _ => e.map Subtype.val) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.inductionOn with
      | _ x y =>
        refine ⟨(mem_edgeSet G).mpr ((mem_edgeSet _).mp he), ?_⟩
        intro hv
        rcases Sym2.mem_iff.mp hv with h | h
        · exact x.2 h.symm
        · exact y.2 h.symm
    · intro e₁ _ e₂ _ hEq
      exact (Sym2.map.injective Subtype.val_injective) hEq
    · intro e he
      induction e using Sym2.inductionOn with
      | _ x y =>
        have hxv : x ≠ v := fun h => he.2 (h ▸ Sym2.mem_mk_left x y)
        have hyv : y ≠ v := fun h => he.2 (h ▸ Sym2.mem_mk_right x y)
        refine ⟨s(⟨x, hxv⟩, ⟨y, hyv⟩), (mem_edgeSet _).mpr ((mem_edgeSet G).mp he.1), rfl⟩
  have h_inc : E_inc.ncard = G.degree v := by
    rw [Set.ncard_eq_toFinset_card', ← card_neighborFinset_eq_degree]
    symm
    refine Finset.card_bij (fun u _ => s(v, u)) ?_ ?_ ?_
    · intro u hu
      rw [Set.mem_toFinset]
      exact ⟨(mem_edgeSet G).mpr ((mem_neighborFinset G v u).mp hu), Sym2.mem_mk_left v u⟩
    · intro u₁ hu₁ u₂ _ hEq
      rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨_, h2⟩
      · exact h
      · exact (((mem_neighborFinset G v u₁).mp hu₁).ne.symm h2).elim
    · intro e he
      rw [Set.mem_toFinset] at he
      induction e using Sym2.inductionOn with
      | _ x y =>
        have hxy : G.Adj x y := (mem_edgeSet G).mp he.1
        rcases Sym2.mem_iff.mp he.2 with rfl | rfl
        · exact ⟨y, (mem_neighborFinset G v y).mpr hxy, rfl⟩
        · exact ⟨x, (mem_neighborFinset G v x).mpr hxy.symm, Sym2.eq_swap⟩
  rw [← hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), h_out, h_inc]

/-- Deleting a vertex of degree `≤ 2` from any graph on `n ≥ 4` vertices with
reliability `≥ 1/2` produces a graph with reliability strictly `> 1/2` (and forces
the deleted vertex to have degree exactly `2`). -/
theorem ge_half_del_deg_le_two_gt_half {n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 4 ≤ n) (hge : 2 ^ G.edgeSet.ncard ≤ 2 * connectingCount G)
    {v : Fin n} (hdv : G.degree v ≤ 2) :
    2 ^ (G.induce ({v}ᶜ : Set (Fin n))).edgeSet.ncard <
      2 * connCount (G.induce ({v}ᶜ : Set (Fin n))) := by
  let G2 := G.induce ({v}ᶜ : Set (Fin n))
  have hedge_del : G.edgeSet.ncard = G2.edgeSet.ncard + G.degree v := edge_card_del_vertex G v
  have hdv_ne0 : G.degree v ≠ 0 := by
    intro h0
    have hcc0 : connectingCount G = 0 := by
      unfold connectingCount
      have he : {F : SimpleGraph (Fin n) | F ≤ G ∧ F.Connected} = ∅ := by
        ext F; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hFG hFc
        obtain ⟨w, hwv⟩ : ∃ w : Fin n, w ≠ v := by
          by_cases h : v = ⟨0, by omega⟩
          · exact ⟨⟨1, by omega⟩, by rw [h]; simp [Fin.ext_iff]⟩
          · exact ⟨⟨0, by omega⟩, Ne.symm h⟩
        obtain ⟨p⟩ := hFc v w
        cases p with
        | nil => exact hwv rfl
        | cons hadj _ =>
          have hmem : _ ∈ G.neighborFinset v := (mem_neighborFinset G v _).mpr (hFG hadj)
          have hpos : 0 < (G.neighborFinset v).card := Finset.card_pos.mpr ⟨_, hmem⟩
          rw [card_neighborFinset_eq_degree, h0] at hpos; omega
      rw [he, Set.ncard_empty]
    rw [hcc0, mul_zero] at hge
    exact absurd hge (not_le.mpr (Nat.two_pow_pos _))
  have hdv_ne1 : G.degree v ≠ 1 := by
    intro h1
    have hnb_card : (G.neighborFinset v).card = 1 := by rw [card_neighborFinset_eq_degree, h1]
    obtain ⟨u, hnb⟩ := Finset.card_eq_one.mp hnb_card
    have hvu : G.Adj v u := (mem_neighborFinset G v u).mp (hnb.symm ▸ mem_singleton_self u)
    have hedge : G.edgeSet.ncard = G2.edgeSet.ncard + 1 := by rw [hedge_del, h1]
    have hcc_le : connectingCount G ≤ connCount G2 := by
      unfold connectingCount connCount
      refine Set.ncard_le_ncard_of_injOn (fun F => F.induce ({v}ᶜ : Set (Fin n)))
        ?_ ?_ (Set.toFinite _)
      · rintro F ⟨hFG, hFc⟩
        refine ⟨fun x y h => hFG h, ?_⟩
        refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨u, hvu.ne.symm⟩, ?_⟩
        rintro ⟨x, hx⟩
        obtain ⟨p⟩ := hFc u x
        have hp' := p.toPath
        have hnotv : v ∉ hp'.1.support := by
          intro hvmem
          have hne_u : v ≠ u := hvu.ne
          have hne_x : v ≠ x := fun h => hx h.symm
          have hdeg_p : ∀ a b : Fin n, F.Adj v a → F.Adj v b → a = b := by
            intro a b ha hb
            have ha' : a ∈ G.neighborFinset v := (mem_neighborFinset G v a).mpr (hFG ha)
            have hb' : b ∈ G.neighborFinset v := (mem_neighborFinset G v b).mpr (hFG hb)
            rw [hnb, mem_singleton] at ha' hb'; exact ha'.trans hb'.symm
          have hwalk_no_v : ∀ {s t : Fin n} (q : F.Walk s t), q.IsPath → s ≠ v → t ≠ v → v ∉ q.support := by
            intro s t q
            induction q with
            | nil => intro _ hs _ h; simp only [Walk.support_nil, List.mem_singleton] at h; exact hs h.symm
            | @cons s a t hsa q' ih =>
              intro hpath hs ht hv
              simp only [Walk.support_cons, List.mem_cons] at hv
              rcases hv with rfl | hv'
              · exact hs rfl
              · by_cases hav : a = v
                · subst hav
                  cases q' with
                  | nil => exact ht rfl
                  | @cons _ b t hvb q'' =>
                    have hsb : s = b := hdeg_p s b hsa.symm hvb
                    have hnodup := hpath.support_nodup
                    simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnodup
                    exact hnodup.1 (Or.inr (hsb ▸ Walk.start_mem_support q''))
                · exact ih hpath.of_cons hav ht hv'
          exact hwalk_no_v hp'.1 hp'.2 hne_u.symm hne_x.symm hvmem
        have hsub : ∀ z ∈ hp'.1.support, z ∈ ({v}ᶜ : Set (Fin n)) := by
          intro z hz hzv; exact hnotv (hzv ▸ hz)
        exact ⟨hp'.1.induce ({v}ᶜ : Set (Fin n)) hsub⟩
      · intro F₁ hF₁ F₂ hF₂ hEq
        have hF₁vu : F₁.Adj v u := by
          obtain ⟨p⟩ := hF₁.2 v u
          cases p with
          | nil => exact (hvu.ne rfl).elim
          | @cons _ b _ hvb _ =>
            have hb : b ∈ G.neighborFinset v := (mem_neighborFinset G v b).mpr (hF₁.1 hvb)
            rw [hnb, mem_singleton] at hb; rwa [hb] at hvb
        have hF₂vu : F₂.Adj v u := by
          obtain ⟨p⟩ := hF₂.2 v u
          cases p with
          | nil => exact (hvu.ne rfl).elim
          | @cons _ b _ hvb _ =>
            have hb : b ∈ G.neighborFinset v := (mem_neighborFinset G v b).mpr (hF₂.1 hvb)
            rw [hnb, mem_singleton] at hb; rwa [hb] at hvb
        ext x y
        by_cases hx : x = v
        · subst hx
          constructor
          · intro h; have hy : y = u := by
              have hm : y ∈ G.neighborFinset x := (mem_neighborFinset G x y).mpr (hF₁.1 h)
              rw [hnb, mem_singleton] at hm; exact hm
            rw [hy]; exact hF₂vu
          · intro h; have hy : y = u := by
              have hm : y ∈ G.neighborFinset x := (mem_neighborFinset G x y).mpr (hF₂.1 h)
              rw [hnb, mem_singleton] at hm; exact hm
            rw [hy]; exact hF₁vu
        · by_cases hy : y = v
          · subst hy
            constructor
            · intro h; have hx' : x = u := by
                have hm : x ∈ G.neighborFinset y := (mem_neighborFinset G y x).mpr (hF₁.1 h.symm)
                rw [hnb, mem_singleton] at hm; exact hm
              rw [hx']; exact hF₂vu.symm
            · intro h; have hx' : x = u := by
                have hm : x ∈ G.neighborFinset y := (mem_neighborFinset G y x).mpr (hF₂.1 h.symm)
                rw [hnb, mem_singleton] at hm; exact hm
              rw [hx']; exact hF₁vu.symm
          · have := congrArg (fun M : SimpleGraph ({v}ᶜ : Set (Fin n)) =>
              M.Adj ⟨x, hx⟩ ⟨y, hy⟩) hEq
            simpa using this
    have hlt_all : connCount G2 < 2 ^ G2.edgeSet.ncard := by
      rw [← all_subgraphs_card G2]
      unfold connCount
      have hbot_not : (⊥ : SimpleGraph ({v}ᶜ : Set (Fin n))) ∉
          {F : SimpleGraph ({v}ᶜ : Set (Fin n)) | F ≤ G2 ∧ F.Connected} := by
        rintro ⟨_, hbc⟩
        have hcard : ({v}ᶜ : Finset (Fin n)).card = n - 1 := by
          rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
        obtain ⟨a, ha, b, hb, hab⟩ : ∃ a : Fin n, a ≠ v ∧ ∃ b : Fin n, b ≠ v ∧ a ≠ b := by
          obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < ({v}ᶜ : Finset (Fin n)).card)
          obtain ⟨b, hb⟩ := Finset.card_pos.mp (by
            rw [Finset.card_erase_of_mem ha]; omega : 0 < (({v}ᶜ : Finset (Fin n)).erase a).card)
          exact ⟨a, by simpa using ha, b, by simpa using (mem_erase.mp hb).2, (mem_erase.mp hb).1.symm⟩
        obtain ⟨p⟩ := hbc ⟨a, ha⟩ ⟨b, hb⟩
        cases p with
        | nil => exact hab rfl
        | cons h _ => exact h.elim
      have hbot_mem : (⊥ : SimpleGraph ({v}ᶜ : Set (Fin n))) ∈ {F : SimpleGraph ({v}ᶜ : Set (Fin n)) | F ≤ G2} := by
        change (⊥ : SimpleGraph ({v}ᶜ : Set (Fin n))) ≤ G2
        exact bot_le
      exact Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr
        ⟨fun _ h => h.1, fun heq => hbot_not (heq.symm ▸ hbot_mem)⟩) (Set.toFinite _)
    rw [hedge, pow_succ'] at hge
    omega
  have hdv2 : G.degree v = 2 := by omega
  have hedge : G.edgeSet.ncard = G2.edgeSet.ncard + 2 := by rw [hedge_del, hdv2]
  have hnb_card : (G.neighborFinset v).card = 2 := by rw [card_neighborFinset_eq_degree, hdv2]
  obtain ⟨u, w, huw, hnb⟩ := Finset.card_eq_two.mp hnb_card
  have hvu : G.Adj v u := (mem_neighborFinset G v u).mp (hnb.symm ▸ mem_insert_self u {w})
  have hvw : G.Adj v w :=
    (mem_neighborFinset G v w).mp (hnb.symm ▸ mem_insert_of_mem (mem_singleton_self w))
  -- Inject connected spanning subgraphs F ≤ G into (F.induce {v}ᶜ, F.Adj v u, F.Adj v w)
  let enc (F : SimpleGraph (Fin n)) : SimpleGraph ({v}ᶜ : Set (Fin n)) × Bool × Bool :=
    (F.induce ({v}ᶜ : Set (Fin n)), decide (F.Adj v u), decide (F.Adj v w))
  let GoodC : Set (SimpleGraph ({v}ᶜ : Set (Fin n)) × Bool × Bool) :=
    {F' : SimpleGraph ({v}ᶜ : Set (Fin n)) | F' ≤ G2 ∧ F'.Connected} ×ˢ
      ({(true, true), (true, false), (false, true)} : Set (Bool × Bool))
  let GoodD : Set (SimpleGraph ({v}ᶜ : Set (Fin n)) × Bool × Bool) :=
    {F' : SimpleGraph ({v}ᶜ : Set (Fin n)) | F' ≤ G2 ∧ ¬ F'.Connected ∧ F' ≠ ⊥} ×ˢ
      ({(true, true)} : Set (Bool × Bool))
  have henc_inj : Set.InjOn enc {F : SimpleGraph (Fin n) | F ≤ G ∧ F.Connected} := by
    intro F₁ hF₁ F₂ hF₂ hEq
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg (fun p => p.2.1) hEq
    have h3 := congrArg (fun p => p.2.2) hEq
    have hadj_u : F₁.Adj v u ↔ F₂.Adj v u := by
      have := congrArg (· = true) h2; simpa [enc] using this
    have hadj_w : F₁.Adj v w ↔ F₂.Adj v w := by
      have := congrArg (· = true) h3; simpa [enc] using this
    have hadj_v : ∀ y : Fin n, F₁.Adj v y ↔ F₂.Adj v y := by
      intro y
      by_cases hyu : y = u
      · subst hyu; exact hadj_u
      · by_cases hyw : y = w
        · subst hyw; exact hadj_w
        · have hnot : ¬ G.Adj v y := by
            intro h; have hm := (mem_neighborFinset G v y).mpr h
            rw [hnb, mem_insert, mem_singleton] at hm; tauto
          exact ⟨fun h => (hnot (hF₁.1 h)).elim, fun h => (hnot (hF₂.1 h)).elim⟩
    ext x y
    by_cases hx : x = v
    · subst hx; exact hadj_v y
    · by_cases hy : y = v
      · subst hy; exact ⟨fun h => (hadj_v x).mp h.symm |>.symm, fun h => (hadj_v x).mpr h.symm |>.symm⟩
      · have := congrArg (fun M : SimpleGraph ({v}ᶜ : Set (Fin n)) => M.Adj ⟨x, hx⟩ ⟨y, hy⟩) h1
        simpa [enc] using this
  have henc_maps : Set.MapsTo enc {F : SimpleGraph (Fin n) | F ≤ G ∧ F.Connected} (GoodC ∪ GoodD) := by
    rintro F ⟨hFG, hFc⟩
    let F' := F.induce ({v}ᶜ : Set (Fin n))
    have hF'le : F' ≤ G2 := fun x y h => hFG h
    have hnot_ff : ¬ (decide (F.Adj v u) = false ∧ decide (F.Adj v w) = false) := by
      rintro ⟨hnu, hnw⟩
      have hnu' : ¬ F.Adj v u := by simpa using hnu
      have hnw' : ¬ F.Adj v w := by simpa using hnw
      obtain ⟨p⟩ := hFc v u
      cases p with
      | nil => exact hvu.ne rfl
      | @cons _ b _ hvb _ =>
        have hb := (mem_neighborFinset G v b).mpr (hFG hvb)
        rw [hnb, mem_insert, mem_singleton] at hb
        rcases hb with rfl | rfl
        · exact hnu' hvb
        · exact hnw' hvb
    by_cases hF'c : F'.Connected
    · left
      refine ⟨⟨hF'le, hF'c⟩, ?_⟩
      cases hbu : decide (F.Adj v u) <;> cases hbw : decide (F.Adj v w) <;> simp_all [enc]
    · right
      have hboth : decide (F.Adj v u) = true ∧ decide (F.Adj v w) = true := by
        by_contra hnot
        -- If v has at most one incident edge in F, then F' must be connected
        apply hF'c
        have hdeg_le1 : ∀ a b : Fin n, F.Adj v a → F.Adj v b → a = b := by
          intro a b ha hb
          have ha' := (mem_neighborFinset G v a).mpr (hFG ha)
          have hb' := (mem_neighborFinset G v b).mpr (hFG hb)
          rw [hnb, mem_insert, mem_singleton] at ha' hb'
          rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
          · rfl
          · exfalso; exact hnot ⟨by simpa using ha, by simpa using hb⟩
          · exfalso; exact hnot ⟨by simpa using hb, by simpa using ha⟩
          · rfl
        have hne_c : Nonempty ({v}ᶜ : Set (Fin n)) := ⟨⟨u, hvu.ne.symm⟩⟩
        refine (connected_iff_exists_forall_reachable F').mpr ⟨⟨u, hvu.ne.symm⟩, ?_⟩
        rintro ⟨x, hx⟩
        obtain ⟨p⟩ := hFc u x
        have hp' := p.toPath
        have hwalk_no_v : ∀ {s t : Fin n} (q : F.Walk s t), q.IsPath → s ≠ v → t ≠ v → v ∉ q.support := by
          intro s t q
          induction q with
          | nil => intro _ hs _ h; simp only [Walk.support_nil, List.mem_singleton] at h; exact hs h.symm
          | @cons s a t hsa q' ih =>
            intro hpath hs ht hv
            simp only [Walk.support_cons, List.mem_cons] at hv
            rcases hv with rfl | hv'
            · exact hs rfl
            · by_cases hav : a = v
              · subst hav
                cases q' with
                | nil => exact ht rfl
                | @cons _ b t hvb q'' =>
                  have hsb : s = b := hdeg_le1 s b hsa.symm hvb
                  have hnodup := hpath.support_nodup
                  simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnodup
                  exact hnodup.1 (Or.inr (hsb ▸ Walk.start_mem_support q''))
              · exact ih hpath.of_cons hav ht hv'
        have hnotv := hwalk_no_v hp'.1 hp'.2 hvu.ne.symm hx
        exact ⟨hp'.1.induce ({v}ᶜ : Set (Fin n)) (fun z hz hzv => hnotv (hzv ▸ hz))⟩
      have hF'ne_bot : F' ≠ ⊥ := by
        intro hbot
        have hFedges : F.edgeSet.ncard ≤ 2 := by
          have hdel := edge_card_del_vertex F v
          have hF'e : F'.edgeSet.ncard = 0 := by
            rw [hbot, edgeSet_bot, Set.ncard_empty]
          have hFv : F.degree v ≤ 2 := by
            rw [← card_neighborFinset_eq_degree]
            calc (F.neighborFinset v).card ≤ (G.neighborFinset v).card :=
                  Finset.card_le_card (fun y hy => (mem_neighborFinset G v y).mpr (hFG ((mem_neighborFinset F v y).mp hy)))
              _ = 2 := hnb_card
          change F.edgeSet.ncard = F'.edgeSet.ncard + F.degree v at hdel
          omega
        have hge3 := connected_edge_card_ge hFc
        omega
      refine ⟨⟨hF'le, hF'c, hF'ne_bot⟩, ?_⟩
      simp [enc, hboth.1, hboth.2]
  have hle_sum : connectingCount G ≤ (GoodC ∪ GoodD).ncard :=
    Set.ncard_le_ncard_of_injOn enc henc_maps henc_inj (Set.toFinite _)
  have hGoodC_card : GoodC.ncard = 3 * connCount G2 := by
    rw [Set.ncard_prod]
    have h3 : ({(true, true), (true, false), (false, true)} : Set (Bool × Bool)).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by decide) (Set.toFinite _),
        Set.ncard_insert_of_notMem (by decide) (Set.toFinite _), Set.ncard_singleton]
    rw [h3, mul_comm]; rfl
  have hGoodD_card : GoodD.ncard + connCount G2 + 1 = 2 ^ G2.edgeSet.ncard := by
    rw [Set.ncard_prod, Set.ncard_singleton, mul_one]
    let D0 : Set (SimpleGraph ({v}ᶜ : Set (Fin n))) := {F' | F' ≤ G2 ∧ ¬ F'.Connected ∧ F' ≠ ⊥}
    let C0 : Set (SimpleGraph ({v}ᶜ : Set (Fin n))) := {F' | F' ≤ G2 ∧ F'.Connected}
    have hbot_disc : ¬ (⊥ : SimpleGraph ({v}ᶜ : Set (Fin n))).Connected := by
      intro hbc
      have hcard : ({v}ᶜ : Finset (Fin n)).card = n - 1 := by
        rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < ({v}ᶜ : Finset (Fin n)).card)
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem ha]; omega : 0 < (({v}ᶜ : Finset (Fin n)).erase a).card)
      obtain ⟨p⟩ := hbc ⟨a, by simpa using ha⟩ ⟨b, by simpa using (mem_erase.mp hb).2⟩
      cases p with
      | nil => exact (mem_erase.mp hb).1 rfl
      | cons h _ => exact h.elim
    have hd1 : Disjoint D0 C0 := Set.disjoint_left.mpr fun _ h1 h2 => h1.2.1 h2.2
    have hbot_not : (⊥ : SimpleGraph ({v}ᶜ : Set (Fin n))) ∉ D0 ∪ C0 := by
      rintro (h | h)
      · exact h.2.2 rfl
      · exact hbot_disc h.2
    have hall : insert (⊥ : SimpleGraph ({v}ᶜ : Set (Fin n))) (D0 ∪ C0) =
        {F' : SimpleGraph ({v}ᶜ : Set (Fin n)) | F' ≤ G2} := by
      ext F'; simp only [Set.mem_insert_iff, Set.mem_union, D0, C0, Set.mem_ofPred_eq]
      constructor
      · rintro (rfl | h | h); exact bot_le; exact h.1; exact h.1
      · intro hF'
        by_cases hb : F' = ⊥
        · exact Or.inl hb
        · by_cases hc : F'.Connected
          · exact Or.inr (Or.inr ⟨hF', hc⟩)
          · exact Or.inr (Or.inl ⟨hF', hc, hb⟩)
    have htot := all_subgraphs_card G2
    rw [← hall, Set.ncard_insert_of_notMem hbot_not (Set.toFinite _),
      Set.ncard_union_eq hd1 (Set.toFinite _) (Set.toFinite _)] at htot
    change D0.ncard + C0.ncard + 1 = 2 ^ G2.edgeSet.ncard
    omega
  have hunion_le : (GoodC ∪ GoodD).ncard ≤ GoodC.ncard + GoodD.ncard := Set.ncard_union_le GoodC GoodD
  rw [hedge, pow_add] at hge
  change 2 ^ G2.edgeSet.ncard * 4 ≤ 2 * connectingCount G at hge
  change 2 ^ G2.edgeSet.ncard < 2 * connCount G2
  omega

private lemma induce_erase_equiv {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (x : (S : Set (Fin n))) (e : (S : Set (Fin n)) ≃ Fin S.card) :
    let H := (G.induce (S : Set (Fin n))).comap e.symm
    connCount (G.induce ((S.erase x.1 : Finset (Fin n)) : Set (Fin n))) =
      connCount (H.induce ({e x}ᶜ : Set (Fin S.card))) ∧
    (G.induce ((S.erase x.1 : Finset (Fin n)) : Set (Fin n))).edgeSet.ncard =
      (H.induce ({e x}ᶜ : Set (Fin S.card))).edgeSet.ncard := by
  intro H
  let φ : ((S.erase x.1 : Finset (Fin n)) : Set (Fin n)) ≃ ({e x}ᶜ : Set (Fin S.card)) :=
    { toFun := fun y =>
        ⟨e ⟨y.1, (mem_erase.mp y.2).2⟩, by
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          intro h
          have heq := e.injective h
          exact (mem_erase.mp y.2).1 (congrArg Subtype.val heq)⟩
      invFun := fun z =>
        ⟨(e.symm z.1).1, mem_erase.mpr ⟨by
          intro h
          apply z.2
          have : e.symm z.1 = x := Subtype.ext h
          simpa using congrArg e this, (e.symm z.1).2⟩⟩
      left_inv := fun y => Subtype.ext (by simp)
      right_inv := fun z => Subtype.ext (by simp) }
  have hcomap : (H.induce ({e x}ᶜ : Set (Fin S.card))).comap φ =
      G.induce ((S.erase x.1 : Finset (Fin n)) : Set (Fin n)) := by
    ext a b
    simp [H, φ]
  have h := connCount_map_equiv (H.induce ({e x}ᶜ : Set (Fin S.card))) φ.symm
  simp only [Equiv.symm_symm, hcomap] at h
  exact h

/-- Every half-connected graph of order `n ≥ 4` contains a nonempty induced `3`-core
`S` with `4 ≤ |S|`, minimum degree `≥ 3`, at least `2|S| - 2` edges, and reliability
`≥ 1/2` (strictly `> 1/2` whenever `S ≠ univ`). -/
theorem half_has_three_core {n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 4 ≤ n) (hhalf : IsHalfConnected G) :
    ∃ S : Finset (Fin n), 4 ≤ S.card ∧
      (∀ x : (S : Set (Fin n)), 3 ≤ (G.induce (S : Set (Fin n))).degree x) ∧
      2 * S.card - 2 ≤ (G.induce (S : Set (Fin n))).edgeSet.ncard ∧
      2 ^ (G.induce (S : Set (Fin n))).edgeSet.ncard ≤
        2 * connCount (G.induce (S : Set (Fin n))) := by
  suffices hrec : ∀ k : ℕ, ∀ S : Finset (Fin n), S.card = k → 4 ≤ k →
      2 ^ (G.induce (S : Set (Fin n))).edgeSet.ncard ≤
        2 * connCount (G.induce (S : Set (Fin n))) →
      ∃ T : Finset (Fin n), 4 ≤ T.card ∧
        (∀ x : (T : Set (Fin n)), 3 ≤ (G.induce (T : Set (Fin n))).degree x) ∧
        2 * T.card - 2 ≤ (G.induce (T : Set (Fin n))).edgeSet.ncard ∧
        2 ^ (G.induce (T : Set (Fin n))).edgeSet.ncard ≤
          2 * connCount (G.induce (T : Set (Fin n))) by
    have huniv_card : (univ : Finset (Fin n)).card = n := by simp
    have huniv_eq : connCount (G.induce ((univ : Finset (Fin n)) : Set (Fin n))) =
        connectingCount G ∧
        (G.induce ((univ : Finset (Fin n)) : Set (Fin n))).edgeSet.ncard = G.edgeSet.ncard := by
      let e : ((univ : Finset (Fin n)) : Set (Fin n)) ≃ Fin n :=
        { toFun := Subtype.val
          invFun := fun i => ⟨i, mem_univ i⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => rfl }
      have hcomap : (G.induce ((univ : Finset (Fin n)) : Set (Fin n))).comap e.symm = G := by
        ext u v; simp [e]
      have h := connCount_map_equiv (G.induce ((univ : Finset (Fin n)) : Set (Fin n))) e
      rw [hcomap] at h
      exact ⟨h.1.symm, h.2.symm⟩
    refine hrec n univ huniv_card hn ?_
    rw [huniv_eq.1, huniv_eq.2]
    unfold IsHalfConnected at hhalf
    omega
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro S hScard hk4 hgeS
    let e : (S : Set (Fin n)) ≃ Fin S.card := Fintype.equivFinOfCardEq (by simp)
    let H : SimpleGraph (Fin S.card) := (G.induce (S : Set (Fin n))).comap e.symm
    have hH := connCount_map_equiv (G.induce (S : Set (Fin n))) e
    have hgeH : 2 ^ H.edgeSet.ncard ≤ 2 * connectingCount H := by
      change 2 ^ H.edgeSet.ncard ≤ 2 * connCount H
      rw [hH.1, hH.2]; exact hgeS
    by_cases hmin3 : ∀ x : (S : Set (Fin n)), 3 ≤ (G.induce (S : Set (Fin n))).degree x
    · refine ⟨S, by omega, hmin3, ?_, hgeS⟩
      by_contra hlt
      have hltH : H.edgeSet.ncard ≤ 2 * S.card - 3 := by rw [hH.2]; omega
      have hstrict := edge_le_2n_sub_3_rel_lt_half (by omega) hltH
      omega
    · push Not at hmin3
      obtain ⟨x, hxdeg⟩ := hmin3
      have hdeg_ex : H.degree (e x) ≤ 2 := by
        have hcard_eq : (H.neighborFinset (e x)).card =
            ((G.induce (S : Set (Fin n))).neighborFinset x).card := by
          refine Finset.card_bij (fun w _ => e.symm w) ?_ ?_ ?_
          · intro w hw
            have hadj : H.Adj (e x) w := (mem_neighborFinset H (e x) w).mp hw
            exact (mem_neighborFinset _ x (e.symm w)).mpr (by simpa [H] using hadj)
          · intro _ _ _ _ h; exact e.symm.injective h
          · intro y hy
            refine ⟨e y, (mem_neighborFinset H (e x) (e y)).mpr ?_, e.symm_apply_apply y⟩
            simpa [H] using (mem_neighborFinset _ x y).mp hy
        rw [← card_neighborFinset_eq_degree, hcard_eq, card_neighborFinset_eq_degree]
        omega
      have hstrict_del := ge_half_del_deg_le_two_gt_half (by omega) hgeH hdeg_ex
      have htr := induce_erase_equiv G S x e
      rw [← htr.1, ← htr.2] at hstrict_del
      let S' := S.erase x.1
      have hstrict_S' : 2 ^ (G.induce (S' : Set (Fin n))).edgeSet.ncard <
          2 * connCount (G.induce (S' : Set (Fin n))) := hstrict_del
      have hS'card : S'.card = k - 1 := by rw [Finset.card_erase_of_mem x.2, hScard]
      have hS'ge4 : 4 ≤ k - 1 := by
        by_contra hlt4
        have hk4eq : k - 1 = 3 := by omega
        let e' : (S' : Set (Fin n)) ≃ Fin 3 := Fintype.equivFinOfCardEq (by simp [hS'card, hk4eq])
        let H' : SimpleGraph (Fin 3) := (G.induce (S' : Set (Fin n))).comap e'.symm
        have hH' := connCount_map_equiv (G.induce (S' : Set (Fin n))) e'
        have hle3 := order_three_rel_le_half H'
        change 2 * connCount H' ≤ 2 ^ H'.edgeSet.ncard at hle3
        rw [hH'.1, hH'.2] at hle3
        omega
      exact ih (k - 1) (by omega) S' hS'card hS'ge4 (le_of_lt hstrict_S')

/-! ### Part 5: Exact mod-4 valuation and exclusion of all wheels `W_k = K_1 ∨ C_k` (`k ≥ 3`) -/

/-- The wheel graph `W_k = K_1 ∨ C_k` on `Fin (k + 1)`. -/
def wheelGraph (k : ℕ) : SimpleGraph (Fin (k + 1)) :=
  joinInd (cycleGraph k) 1

private lemma cycleGraph_step_reachable {k : ℕ} (hk : 3 ≤ k) (a : Fin k) :
    ∀ d : ℕ, (cycleGraph k).Reachable a ⟨(a.val + d) % k, Nat.mod_lt _ (by omega)⟩ := by
  intro d
  induction d with
  | zero =>
    have : (⟨(a.val + 0) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = a := by
      apply Fin.ext; simp [Nat.mod_eq_of_lt a.isLt]
    rw [this]
  | succ d ih =>
    let cur : Fin k := ⟨(a.val + d) % k, Nat.mod_lt _ (by omega)⟩
    let nxt : Fin k := ⟨(a.val + (d + 1)) % k, Nat.mod_lt _ (by omega)⟩
    have hadj : (cycleGraph k).Adj cur nxt := by
      refine ⟨?_, Or.inl ?_⟩
      · intro h
        have hv := congrArg Fin.val h
        dsimp only [cur, nxt] at hv
        have hmod : (cur.val + 1) % k = nxt.val := by
          dsimp only [cur, nxt]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
        by_cases hc : cur.val + 1 = k
        · rw [hc, Nat.mod_self] at hmod; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · dsimp only [cur, nxt]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
    exact ih.trans hadj.reachable

private lemma cycleGraph_connected {k : ℕ} (hk : 3 ≤ k) : (cycleGraph k).Connected := by
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨0, by omega⟩, fun x => ?_⟩
  have h := cycleGraph_step_reachable hk ⟨0, by omega⟩ x.val
  have heq : (⟨(0 + x.val) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = x := by
    apply Fin.ext; simp [Nat.mod_eq_of_lt x.isLt]
  rwa [heq] at h

private lemma cycleGraph_deleteEdge_connected {k : ℕ} (hk : 3 ≤ k)
    (e : Sym2 (Fin k)) (he : e ∈ (cycleGraph k).edgeSet) :
    ((cycleGraph k).deleteEdges {e}).Connected := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    have huv : (cycleGraph k).Adj u v := (mem_edgeSet _).mp he
    -- Orient the missing edge so it is (i, (i+1)%k)
    have horient : ∃ i : Fin k, s(u, v) = s(i, ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
      rcases huv.2 with h1 | h2
      · exact ⟨u, by congr 1; exact Fin.ext h1.symm⟩
      · exact ⟨v, by rw [Sym2.eq_swap]; congr 1; exact Fin.ext h2.symm⟩
    obtain ⟨i, hi⟩ := horient
    rw [hi]
    let start : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    let F := (cycleGraph k).deleteEdges {s(i, start)}
    have hstep : ∀ d : ℕ, d < k →
        F.Reachable start ⟨(start.val + d) % k, Nat.mod_lt _ (by omega)⟩ := by
      intro d
      induction d with
      | zero =>
        intro _
        have : (⟨(start.val + 0) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = start := by
          apply Fin.ext; simp [Nat.mod_eq_of_lt start.isLt]
        rw [this]
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        let cur : Fin k := ⟨(start.val + d) % k, Nat.mod_lt _ (by omega)⟩
        let nxt : Fin k := ⟨(start.val + (d + 1)) % k, Nat.mod_lt _ (by omega)⟩
        have hcur_ne_i : cur ≠ i := by
          intro h
          have hv := congrArg Fin.val h
          dsimp only [cur, start] at hv
          have hmod : (i.val + (d + 1)) % k = i.val := by
            have := hv
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at this
            rw [show i.val + (d + 1) = i.val + 1 + d by omega]
            exact this
          have hiLt := i.isLt
          by_cases hsum : i.val + (d + 1) < k
          · rw [Nat.mod_eq_of_lt hsum] at hmod; omega
          · rw [show i.val + (d + 1) = k + (i.val + (d + 1) - k) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega)] at hmod; omega
        have hnxt_ne_start : nxt ≠ start := by
          intro h
          have hv := congrArg Fin.val h
          dsimp only [nxt] at hv
          have hsLt := start.isLt
          by_cases hsum : start.val + (d + 1) < k
          · rw [Nat.mod_eq_of_lt hsum] at hv; omega
          · rw [show start.val + (d + 1) = k + (start.val + (d + 1) - k) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
        have hcur_adj : (cycleGraph k).Adj cur nxt := by
          refine ⟨?_, Or.inl ?_⟩
          · intro h
            have hv := congrArg Fin.val h
            have hmod : (cur.val + 1) % k = nxt.val := by
              dsimp only [cur, nxt]
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
            by_cases hc : cur.val + 1 = k
            · rw [hc, Nat.mod_self] at hmod; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
          · dsimp only [cur, nxt]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
        have hne_edge : s(cur, nxt) ≠ s(i, start) := by
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact hcur_ne_i h1
          · -- cur = start and nxt = i, impossible for k ≥ 3
            have hcur_s : cur.val = start.val := congrArg Fin.val h1
            have hd0 : d = 0 := by
              dsimp only [cur] at hcur_s
              have hsLt := start.isLt
              by_cases hsum : start.val + d < k
              · rw [Nat.mod_eq_of_lt hsum] at hcur_s; omega
              · rw [show start.val + d = k + (start.val + d - k) by omega, Nat.add_mod_left,
                  Nat.mod_eq_of_lt (by omega)] at hcur_s; omega
            subst hd0
            have hnxt_i : nxt.val = i.val := congrArg Fin.val h2
            dsimp only [nxt, start] at hnxt_i
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at hnxt_i
            have hiLt := i.isLt
            by_cases h2k : i.val + 2 < k
            · rw [Nat.mod_eq_of_lt h2k] at hnxt_i; omega
            · rw [show i.val + 1 + 1 = k + (i.val + 2 - k) by omega, Nat.add_mod_left,
                Nat.mod_eq_of_lt (by omega)] at hnxt_i; omega
        have hadjF : F.Adj cur nxt := by
          rw [deleteEdges_adj]; exact ⟨hcur_adj, by simpa using hne_edge⟩
        exact hprev.trans hadjF.reachable
    refine (connected_iff_exists_forall_reachable F).mpr ⟨start, fun x => ?_⟩
    let d := (x.val + k - start.val) % k
    have hdx : (⟨(start.val + d) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = x := by
      apply Fin.ext
      change (start.val + (x.val + k - start.val) % k) % k = x.val
      have hx := x.isLt; have hs := start.isLt
      rw [Nat.add_mod_mod, show start.val + (x.val + k - start.val) = k + x.val by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt hx]
    rw [← hdx]
    exact hstep d (Nat.mod_lt _ (by omega))

/-- Exact connected spanning subgraph count of the cycle graph `C_k`: `C(C_k) = k + 1` (`k ≥ 3`). -/
theorem cycleGraph_connCount {k : ℕ} (hk : 3 ≤ k) :
    connectingCount (cycleGraph k) = k + 1 := by
  let C := cycleGraph k
  let Del : Set (SimpleGraph (Fin k)) := (fun e => C.deleteEdges {e}) '' C.edgeSet
  have hset : {F : SimpleGraph (Fin k) | F ≤ C ∧ F.Connected} = insert C Del := by
    ext F
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Del, Set.mem_image]
    constructor
    · rintro ⟨hFC, hFconn⟩
      have hge := connected_edge_card_ge hFconn
      have hsub : F.edgeSet ⊆ C.edgeSet := SimpleGraph.edgeSet_mono hFC
      have hCcard : C.edgeSet.ncard = k := cycleGraph_edge_card hk
      have hdiff : (C.edgeSet \ F.edgeSet).ncard + F.edgeSet.ncard = k := by
        have hdisj : Disjoint (C.edgeSet \ F.edgeSet) F.edgeSet := Set.disjoint_sdiff_left
        have hunion : (C.edgeSet \ F.edgeSet) ∪ F.edgeSet = C.edgeSet := by
          ext e; simp only [Set.mem_union, Set.mem_sdiff]
          exact ⟨fun h => h.elim And.left (fun hf => hsub hf), fun he => by by_cases hf : e ∈ F.edgeSet <;> tauto⟩
        rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion, hCcard]
      by_cases h0 : (C.edgeSet \ F.edgeSet).ncard = 0
      · left
        have he : C.edgeSet \ F.edgeSet = ∅ := (Set.ncard_eq_zero (hs := Set.toFinite _)).mp h0
        have heq : F.edgeSet = C.edgeSet := by
          refine Set.Subset.antisymm hsub fun e heC => ?_
          by_contra hnF
          have : e ∈ C.edgeSet \ F.edgeSet := ⟨heC, hnF⟩
          rw [he] at this; exact this
        ext u v; rw [← mem_edgeSet, heq, mem_edgeSet]
      · right
        have h1 : (C.edgeSet \ F.edgeSet).ncard = 1 := by omega
        obtain ⟨e, he_eq⟩ := Set.ncard_eq_one.mp h1
        have heC : e ∈ C.edgeSet := (he_eq ▸ Set.mem_singleton e).1
        refine ⟨e, heC, ?_⟩
        ext u v
        rw [← mem_edgeSet, ← mem_edgeSet, SimpleGraph.edgeSet_deleteEdges]
        have hF_eq : F.edgeSet = C.edgeSet \ {e} := by
          ext s
          simp only [Set.mem_sdiff, Set.mem_singleton_iff]
          constructor
          · intro hs
            refine ⟨hsub hs, ?_⟩
            intro rfl
            exact (he_eq ▸ Set.mem_singleton s).2 hs
          · rintro ⟨hsC, hne⟩
            by_contra hns
            have : s ∈ C.edgeSet \ F.edgeSet := ⟨hsC, hns⟩
            rw [he_eq] at this
            exact hne this
        rw [hF_eq]
    · rintro (rfl | ⟨e, heC, rfl⟩)
      · exact ⟨le_rfl, cycleGraph_connected hk⟩
      · exact ⟨SimpleGraph.deleteEdges_le {e}, cycleGraph_deleteEdge_connected hk e heC⟩
  have hnotmem : C ∉ Del := by
    rintro ⟨e, heC, hEq⟩
    have := congrArg (fun M : SimpleGraph (Fin k) => e ∈ M.edgeSet) hEq
    simp only [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff,
      not_true_eq_false, and_false] at this
    rw [← this] at heC
    exact heC
  have hDel_card : Del.ncard = k := by
    trans C.edgeSet.ncard
    · refine Set.InjOn.ncard_image ?_
      intro e₁ he₁ e₂ he₂ hEq
      by_contra hne
      have := congrArg (fun M : SimpleGraph (Fin k) => e₁ ∈ M.edgeSet) hEq
      simp only [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff,
        not_true_eq_false, and_false] at this
      exact this.symm ▸ ⟨he₁, hne⟩
    · exact cycleGraph_edge_card hk
  unfold connectingCount
  rw [hset, Set.ncard_insert_of_notMem hnotmem (Set.toFinite _), hDel_card]

private lemma cycleGraph_del_singleton_connCount {k : ℕ} (hk : 3 ≤ k) (v : Fin k) :
    connCount ((cycleGraph k).induce (({v}ᶜ : Finset (Fin k)) : Set (Fin k))) = 1 := by
  let S : Finset (Fin k) := {v}ᶜ
  let H := (cycleGraph k).induce (S : Set (Fin k))
  let e : Fin (k - 1) ≃ (S : Set (Fin k)) :=
    { toFun := fun i =>
        ⟨⟨(v.val + 1 + i.val) % k, Nat.mod_lt _ (by omega)⟩, by
          simp only [Finset.mem_coe, S, mem_compl, mem_singleton]
          intro heq
          have hv := congrArg Fin.val heq
          dsimp only at hv
          have hvLt := v.isLt; have hiLt := i.isLt
          by_cases hs : v.val + 1 + i.val < k
          · rw [Nat.mod_eq_of_lt hs] at hv; omega
          · rw [show v.val + 1 + i.val = k + (v.val + 1 + i.val - k) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega⟩
      invFun := fun x =>
        ⟨(x.1.val + k - (v.val + 1)) % k, by
          have hxne : x.1 ≠ v := by simpa [S] using x.2
          have hxLt := x.1.isLt; have hvLt := v.isLt
          have hxval : x.1.val ≠ v.val := fun h => hxne (Fin.ext h)
          by_cases hgt : v.val < x.1.val
          · rw [show x.1.val + k - (v.val + 1) = k + (x.1.val - v.val - 1) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega⟩
      left_inv := fun i => by
        apply Fin.ext
        dsimp only
        have hvLt := v.isLt; have hiLt := i.isLt
        by_cases hs : v.val + 1 + i.val < k
        · rw [Nat.mod_eq_of_lt hs, show v.val + 1 + i.val + k - (v.val + 1) = k + i.val by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        · have hm1 : (v.val + 1 + i.val) % k = v.val + 1 + i.val - k := by
            conv_lhs => rw [show v.val + 1 + i.val = k + (v.val + 1 + i.val - k) by omega]
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hm1, show v.val + 1 + i.val - k + k - (v.val + 1) = i.val by omega,
            Nat.mod_eq_of_lt (by omega)]
      right_inv := fun x => by
        apply Subtype.ext; apply Fin.ext
        dsimp only
        have hxne : x.1 ≠ v := by simpa [S] using x.2
        have hxLt := x.1.isLt; have hvLt := v.isLt
        have hxval : x.1.val ≠ v.val := fun h => hxne (Fin.ext h)
        by_cases hgt : v.val < x.1.val
        · have hm1 : (x.1.val + k - (v.val + 1)) % k = x.1.val - v.val - 1 := by
            rw [show x.1.val + k - (v.val + 1) = k + (x.1.val - v.val - 1) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hm1, show v.val + 1 + (x.1.val - v.val - 1) = x.1.val by omega,
            Nat.mod_eq_of_lt hxLt]
        · have hm1 : (x.1.val + k - (v.val + 1)) % k = x.1.val + k - (v.val + 1) :=
            Nat.mod_eq_of_lt (by omega)
          rw [hm1, show v.val + 1 + (x.1.val + k - (v.val + 1)) = k + x.1.val by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt hxLt] }
  have hcomap : H.comap e = pathGraph (k - 1) := by
    ext i j
    simp only [H, comap_adj, Function.Embedding.coe_subtype, cycleGraph, pathGraph, e,
      Equiv.coe_fn_mk]
    have hi := i.isLt; have hj := j.isLt; have hv := v.isLt
    constructor
    · rintro ⟨hne, h1 | h2⟩
      · left
        have hmod : (v.val + 1 + (i.val + 1)) % k = (v.val + 1 + j.val) % k := by
          rw [Nat.mod_add_mod] at h1
          simpa [add_assoc] using h1
        by_cases h1lt : v.val + 1 + (i.val + 1) < k <;> by_cases h2lt : v.val + 1 + j.val < k
        · rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hmod; omega
        · rw [Nat.mod_eq_of_lt h1lt,
            show v.val + 1 + j.val = k + (v.val + 1 + j.val - k) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hmod; omega
        · by_cases heqk : v.val + 1 + (i.val + 1) = k
          · rw [heqk, Nat.mod_self, Nat.mod_eq_of_lt h2lt] at hmod; omega
          · rw [show v.val + 1 + (i.val + 1) = k + (v.val + 1 + (i.val + 1) - k) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2lt] at hmod; omega
        · rw [show v.val + 1 + (i.val + 1) = k + (v.val + 1 + (i.val + 1) - k) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega),
            show v.val + 1 + j.val = k + (v.val + 1 + j.val - k) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · right
        have hmod : (v.val + 1 + (j.val + 1)) % k = (v.val + 1 + i.val) % k := by
          rw [Nat.mod_add_mod] at h2
          simpa [add_assoc] using h2
        by_cases h1lt : v.val + 1 + (j.val + 1) < k <;> by_cases h2lt : v.val + 1 + i.val < k
        · rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hmod; omega
        · rw [Nat.mod_eq_of_lt h1lt,
            show v.val + 1 + i.val = k + (v.val + 1 + i.val - k) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hmod; omega
        · by_cases heqk : v.val + 1 + (j.val + 1) = k
          · rw [heqk, Nat.mod_self, Nat.mod_eq_of_lt h2lt] at hmod; omega
          · rw [show v.val + 1 + (j.val + 1) = k + (v.val + 1 + (j.val + 1) - k) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2lt] at hmod; omega
        · rw [show v.val + 1 + (j.val + 1) = k + (v.val + 1 + (j.val + 1) - k) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega),
            show v.val + 1 + i.val = k + (v.val + 1 + i.val - k) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · rintro (h | h)
      · refine ⟨fun heq => by have := e.injective (Subtype.ext heq); omega, Or.inl ?_⟩
        rw [Nat.mod_add_mod, add_assoc, h]
      · refine ⟨fun heq => by have := e.injective (Subtype.ext heq); omega, Or.inr ?_⟩
        rw [Nat.mod_add_mod, add_assoc, h]
  have htr := (connCount_map_equiv H e.symm).1
  simp only [Equiv.symm_symm, hcomap] at htr
  rw [← htr]
  -- Path on `k - 1 ≥ 2` vertices is a tree, so `connCount (pathGraph (k - 1)) = 1`.
  have hpath_conn : (pathGraph (k - 1)).Connected := by
    refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨0, by omega⟩, fun x => ?_⟩
    have hrec : ∀ d : ℕ, (hd : d < k - 1) → (pathGraph (k - 1)).Reachable ⟨0, by omega⟩ ⟨d, hd⟩ := by
      intro d
      induction d with
      | zero => intro _; exact Reachable.refl _
      | succ d ih =>
        intro hd
        have hadj : (pathGraph (k - 1)).Adj ⟨d, by omega⟩ ⟨d + 1, hd⟩ := Or.inl rfl
        exact (ih (by omega)).trans hadj.reachable
    exact hrec x.val x.isLt
  unfold connCount
  have heq_set : {F : SimpleGraph (Fin (k - 1)) | F ≤ pathGraph (k - 1) ∧ F.Connected} =
      {pathGraph (k - 1)} := by
    ext F
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hFP, hFc⟩
      have hge := connected_edge_card_ge hFc
      have hpe := pathGraph_edge_card (k := k - 1) (by omega)
      have heset : F.edgeSet = (pathGraph (k - 1)).edgeSet :=
        Set.eq_of_subset_of_ncard_le (SimpleGraph.edgeSet_mono hFP) (by omega) (Set.toFinite _)
      ext u v; rw [← mem_edgeSet, heset, mem_edgeSet]
    · rintro rfl; exact ⟨le_rfl, hpath_conn⟩
  rw [heq_set, Set.ncard_singleton]

private lemma cycleGraph_del_indep_ge_two_not_conn {k : ℕ} (hk : 3 ≤ k)
    (S : Finset (Fin k)) (hSc : 2 ≤ Sᶜ.card)
    (hind : ∀ u ∈ Sᶜ, ∀ v ∈ Sᶜ, ¬ (cycleGraph k).Adj u v) :
    ¬ ((cycleGraph k).induce (S : Set (Fin k))).Connected := by
  obtain ⟨u, hu, v, hv, huv⟩ : ∃ u ∈ Sᶜ, ∃ v ∈ Sᶜ, u.val < v.val := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < Sᶜ.card)
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem ha]; omega : 0 < (Sᶜ.erase a).card)
    have hne : a ≠ b := (mem_erase.mp hb).1.symm
    have hb' := (mem_erase.mp hb).2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨a, ha, b, hb', hlt⟩
    · exact ⟨b, hb', a, ha, hgt⟩
  have hnadj : ¬ (cycleGraph k).Adj u v := hind u hu v hv
  have huLt := u.isLt; have hvLt := v.isLt
  have hgap1 : u.val + 1 < v.val := by
    by_contra hge
    have heq : u.val + 1 = v.val := by omega
    apply hnadj
    exact ⟨Fin.ne_of_val_ne (by omega), Or.inl (by rw [heq, Nat.mod_eq_of_lt hvLt])⟩
  let a : Fin k := ⟨u.val + 1, by omega⟩
  have hua : (cycleGraph k).Adj u a :=
    ⟨Fin.ne_of_val_ne (by dsimp [a]; omega), Or.inl (by dsimp [a]; rw [Nat.mod_eq_of_lt (by omega)])⟩
  have haS : a ∈ S := by
    by_contra hna
    exact hind u hu a (mem_compl.mpr hna) hua
  let b : Fin k := ⟨(v.val + 1) % k, Nat.mod_lt _ (by omega)⟩
  have hvb : (cycleGraph k).Adj v b := by
    refine ⟨?_, Or.inl rfl⟩
    intro heq
    have hval := congrArg Fin.val heq
    dsimp only [b] at hval
    by_cases hv1 : v.val + 1 = k
    · rw [hv1, Nat.mod_self] at hval; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
  have hbS : b ∈ S := by
    by_contra hnb
    exact hind v hv b (mem_compl.mpr hnb) hvb
  let A : Set (Fin k) := {x | u.val < x.val ∧ x.val < v.val}
  have haA : a ∈ A := by dsimp [A, a]; omega
  have hbA : b ∉ A := by
    intro hmem
    have h1 : u.val < b.val := hmem.1
    have h2 : b.val < v.val := hmem.2
    have hbv : b.val = (v.val + 1) % k := rfl
    rw [hbv] at h1 h2
    by_cases hv1 : v.val + 1 = k
    · rw [hv1, Nat.mod_self] at h1; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
  intro hconn
  obtain ⟨w⟩ := hconn ⟨a, haS⟩ ⟨b, hbS⟩
  have hstay : ∀ {x y : (S : Set (Fin k))},
      ((cycleGraph k).induce (S : Set (Fin k))).Walk x y → x.1 ∈ A → y.1 ∈ A := by
    intro x y p
    induction p with
    | nil => exact id
    | @cons x z y hxz _ ih =>
      intro hxA
      apply ih
      have hxz' : (cycleGraph k).Adj x.1 z.1 := hxz
      have hzne_u : z.1 ≠ u := fun h => (mem_compl.mp hu) (h ▸ z.2)
      have hzne_v : z.1 ≠ v := fun h => (mem_compl.mp hv) (h ▸ z.2)
      have hxu : u.val < x.1.val := hxA.1
      have hxv : x.1.val < v.val := hxA.2
      have hzLt := z.1.isLt
      change u.val < z.1.val ∧ z.1.val < v.val
      rcases hxz'.2 with h1 | h2
      · rw [Nat.mod_eq_of_lt (by omega)] at h1
        have : z.1.val ≠ v.val := fun h => hzne_v (Fin.ext h)
        omega
      · by_cases hz1 : z.1.val + 1 = k
        · rw [hz1, Nat.mod_self] at h2; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h2
          have : z.1.val ≠ u.val := fun h => hzne_u (Fin.ext h)
          omega
  exact hbA (hstay w haA)

/-- Exact 2-adic valuation `v_2(C(W_k)) = 1` for every wheel graph `W_k = K_1 ∨ C_k` (`k ≥ 3`). -/
theorem wheelGraph_v2_one {k : ℕ} (hk : 3 ≤ k) :
    2 ∣ connectingCount (wheelGraph k) ∧ ¬ 4 ∣ connectingCount (wheelGraph k) := by
  let H := cycleGraph k
  have hmod4 := apex_connCount_mod_four H
  have hE : H.edgeSet.ncard = k := cycleGraph_edge_card hk
  have h4E : (4 : ℤ) ∣ (2 ^ H.edgeSet.ncard : ℤ) := by
    rw [hE, show k = 2 + (k - 2) by omega, pow_add]
    exact ⟨(2 : ℤ) ^ (k - 2), by ring⟩
  let f (S : Finset (Fin k)) : ℕ :=
    connCount (H.induce (S : Set (Fin k))) *
      2 ^ (H.induce ((Sᶜ : Finset (Fin k)) : Set (Fin k))).edgeSet.ncard
  let T := univ.filter (fun S : Finset (Fin k) => 2 ≤ S.card)
  let Sing := (univ : Finset (Fin k)).image (fun v => ({v}ᶜ : Finset (Fin k)))
  have huniv_T : univ ∈ T := mem_filter.mpr ⟨mem_univ _, by simp; omega⟩
  have hSing_sub : Sing ⊆ T := by
    intro S hS
    obtain ⟨v, _, rfl⟩ := mem_image.mp hS
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]; omega
  have huniv_not_Sing : univ ∉ Sing := by
    intro h
    obtain ⟨v, _, hv⟩ := mem_image.mp h
    have : v ∈ ({v}ᶜ : Finset (Fin k)) := hv ▸ mem_univ v
    simp at this
  have hrest_even : ∀ S ∈ T \ insert univ Sing, f S % 2 = 0 := by
    intro S hS
    have hST := (mem_sdiff.mp hS).1
    have hnot := (mem_sdiff.mp hS).2
    have hne_u : S ≠ univ := fun h => hnot (mem_insert_of_mem (by rw [h] at hnot; exact (hnot (mem_insert_self _ _)).elim))
    have hSc_pos : 1 ≤ Sᶜ.card := by
      have : S.card < k := by
        have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ S, hne_u⟩)
        simpa using hlt
      rw [Finset.card_compl, Fintype.card_fin]; omega
    have hSc_ge2 : 2 ≤ Sᶜ.card := by
      by_contra hlt2
      have h1 : Sᶜ.card = 1 := by omega
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
      apply hnot
      refine mem_insert_of_mem (mem_image.mpr ⟨v, mem_univ v, ?_⟩)
      rw [← hv, compl_compl]
    by_cases hind : ∀ u ∈ Sᶜ, ∀ v ∈ Sᶜ, ¬ H.Adj u v
    · have hdisc := cycleGraph_del_indep_ge_two_not_conn hk S hSc_ge2 hind
      have h0 : connCount (H.induce (S : Set (Fin k))) = 0 := by
        unfold connCount
        have he : {F : SimpleGraph (S : Set (Fin k)) |
            F ≤ H.induce (S : Set (Fin k)) ∧ F.Connected} = ∅ := by
          ext F; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro hFH hFc; exact hdisc (hFc.mono hFH)
        rw [he, Set.ncard_empty]
      simp [f, h0]
    · push Not at hind
      obtain ⟨u, hu, v, hv, huv⟩ := hind
      have hpos : 1 ≤ (H.induce ((Sᶜ : Finset (Fin k)) : Set (Fin k))).edgeSet.ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨s(⟨u, hu⟩, ⟨v, hv⟩), (mem_edgeSet _).mpr huv⟩
      have h2 : 2 ∣ 2 ^ (H.induce ((Sᶜ : Finset (Fin k)) : Set (Fin k))).edgeSet.ncard :=
        dvd_pow_self 2 (by omega)
      exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h2 _)
  have hf_univ : f univ = k + 1 := by
    have hEc : (H.induce (((univ : Finset (Fin k))ᶜ : Finset (Fin k)) : Set (Fin k))).edgeSet.ncard = 0 := by
      have he : (H.induce (((univ : Finset (Fin k))ᶜ : Finset (Fin k)) : Set (Fin k))).edgeSet = ∅ := by
        ext e; induction e using Sym2.inductionOn with
        | _ x _ => have hx := x.2; simp at hx
      rw [he, Set.ncard_empty]
    have hc : connCount (H.induce ((univ : Finset (Fin k)) : Set (Fin k))) = connectingCount H := by
      let e : ((univ : Finset (Fin k)) : Set (Fin k)) ≃ Fin k :=
        { toFun := Subtype.val, invFun := fun i => ⟨i, mem_univ i⟩,
          left_inv := fun _ => Subtype.ext rfl, right_inv := fun _ => rfl }
      have hcomap : (H.induce ((univ : Finset (Fin k)) : Set (Fin k))).comap e.symm = H := by
        ext u v; simp [e]
      have h := (connCount_map_equiv (H.induce ((univ : Finset (Fin k)) : Set (Fin k))) e).1
      rw [hcomap] at h; exact h.symm
    simp only [f, hEc, pow_zero, mul_one, hc]
    exact cycleGraph_connCount hk
  have hf_sing : ∀ v : Fin k, f ({v}ᶜ : Finset (Fin k)) = 1 := by
    intro v
    have hEc : (H.induce ((({v}ᶜ : Finset (Fin k))ᶜ : Finset (Fin k)) : Set (Fin k))).edgeSet.ncard = 0 := by
      have he : (H.induce ((({v}ᶜ : Finset (Fin k))ᶜ : Finset (Fin k)) : Set (Fin k))).edgeSet = ∅ := by
        ext e; induction e using Sym2.inductionOn with
        | _ x y =>
          simp only [mem_edgeSet, Set.mem_empty_iff_false, iff_false]
          intro hxy
          have hx : x.1 = v := by simpa using x.2
          have hy : y.1 = v := by simpa using y.2
          exact hxy.ne (Subtype.ext (hx.trans hy.symm))
      rw [he, Set.ncard_empty]
    simp only [f, hEc, pow_zero, mul_one]
    exact cycleGraph_del_singleton_connCount hk v
  have hsum_split : ∑ S ∈ T, f S = f univ + (∑ S ∈ Sing, f S) + ∑ S ∈ T \ insert univ Sing, f S := by
    have hsub : insert univ Sing ⊆ T := insert_subset huniv_T hSing_sub
    rw [← Finset.sum_sdiff hsub, Finset.sum_insert huniv_not_Sing]
    omega
  have hSing_sum : ∑ S ∈ Sing, f S = k := by
    rw [Finset.sum_image (fun u _ v _ h => by
      have := congrArg compl h
      simp only [compl_compl] at this
      exact Finset.singleton_injective this)]
    rw [Finset.sum_congr rfl (fun v _ => hf_sing v), sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  have hrest_sum_even : 2 ∣ ∑ S ∈ T \ insert univ Sing, f S := by
    refine Finset.dvd_sum (fun S hS => Nat.dvd_of_mod_eq_zero (hrest_even S hS))
  have hsum_odd : Odd (∑ S ∈ T, f S) := by
    rw [hsum_split, hf_univ, hSing_sum]
    obtain ⟨q, hq⟩ := hrest_sum_even
    exact ⟨k + q, by omega⟩
  have hmod4_two : (connectingCount (wheelGraph k) : ℤ) ≡ 2 [ZMOD 4] := by
    refine hmod4.trans ?_
    obtain ⟨q, hq⟩ := h4E
    obtain ⟨m, hm⟩ := hsum_odd
    have hcast : (∑ S ∈ T, (f S : ℤ)) = 2 * (m : ℤ) + 1 := by
      have := congrArg (Nat.cast (R := ℤ)) hm
      push_cast at this
      exact this
    rw [hq, show (∑ S ∈ T, (connCount (H.induce (S : Set (Fin k))) *
      2 ^ (H.induce ((Sᶜ : Finset (Fin k)) : Set (Fin k))).edgeSet.ncard : ℤ)) =
      ∑ S ∈ T, (f S : ℤ) by rfl, hcast, Int.modEq_iff_dvd]
    exact ⟨m + 1 - q, by ring⟩
  rw [Int.modEq_iff_dvd] at hmod4_two
  obtain ⟨t, ht⟩ := hmod4_two
  constructor
  · have : (2 : ℤ) ∣ (connectingCount (wheelGraph k) : ℤ) := ⟨1 - 2 * t, by linarith⟩
    exact Int.ofNat_dvd.mp this
  · intro h4
    obtain ⟨r, hr⟩ := h4
    have hr' : (connectingCount (wheelGraph k) : ℤ) = 4 * (r : ℤ) := by exact_mod_cast hr
    omega

/-- No wheel graph `W_k = K_1 ∨ C_k` (`k ≥ 3`) is half-connected. -/
theorem wheelGraph_not_half {k : ℕ} (hk : 3 ≤ k) :
    ¬ IsHalfConnected (wheelGraph k) := by
  intro hhalf
  have hE : (wheelGraph k).edgeSet.ncard = 2 * k := by
    unfold wheelGraph
    rw [joinInd_edge_card, cycleGraph_edge_card hk]
    omega
  have h4 : 4 ∣ connectingCount (wheelGraph k) := by
    unfold IsHalfConnected at hhalf
    rw [hE, show 2 * k = 3 + (2 * k - 3) by omega, pow_add] at hhalf
    exact ⟨2 ^ (2 * k - 3), by omega⟩
  exact (wheelGraph_v2_one hk).2 h4

#print axioms connected_edge_card_ge
#print axioms edge_le_2n_sub_3_rel_lt_half
#print axioms half_edge_card_ge_two_n_sub_two
#print axioms two_degenerate_edge_le
#print axioms two_degenerate_rel_lt_half
#print axioms two_degenerate_half_iff
#print axioms avg_deg_le_three_half_iff
#print axioms max_deg_le_three_half_iff
#print axioms fanGraph_rel_lt_half
#print axioms fanGraph_half_iff
#print axioms prismGraph_rel_lt_half
#print axioms prismGraph_not_half
#print axioms mobiusLadder_rel_lt_half
#print axioms mobiusLadder_not_half
#print axioms ge_half_del_deg_le_two_gt_half
#print axioms half_has_three_core
#print axioms cycleGraph_connCount
#print axioms wheelGraph_v2_one
#print axioms wheelGraph_not_half
end OMA.S_half_connected_spanning_subgraphs.SparseEdgeAndWheels
