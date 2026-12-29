import DegenerateBound

/-! Universal structural properties of every half-connected finite simple graph.

Main results:
* `half_no_cut_vertex`: for `3 ≤ n`, every half-connected graph is 2-connected.
* `half_no_bridge`: for `3 ≤ n`, every half-connected graph is bridgeless.
* `half_min_deg_ge_two`: for `3 ≤ n`, every vertex has degree `≥ 2`.
* `half_two_edge_cut_bounds`: any 2-edge-cut with both sides of size `≥ 2`
  induces subgraphs strictly above reliability `1/2` on both sides, and both
  sides have size `≥ 4`.
* `half_no_adj_deg2`: for `4 ≤ n`, no two adjacent vertices both have degree `2`.
* `half_indep_small_deg_card_le`: any independent set of vertices of degree `≤ d`
  satisfies `(2 ^ d) ^ |I| ≤ 2 * (2 ^ d - 1) ^ |I|`, with sharp consequences
  `≤ 2` for `d = 2`, `≤ 5` for `d = 3`, and `≤ 10` for `d = 4`.
* `half_at_most_two_deg2`: for `4 ≤ n`, at most `2` vertices have degree `2`.
* `half_deg2_del_gt_half`: for `4 ≤ n`, deleting any vertex of degree `2`
  strictly raises reliability above `1/2`. -/
namespace OMA.S_half_connected_spanning_subgraphs.Structure
open SimpleGraph Finset Degenerate
open scoped Classical

/-! ### Reliability helpers on arbitrary finite vertex types -/

noncomputable def connCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  {H : SimpleGraph V | H ≤ G ∧ H.Connected}.ncard

lemma connCount_eq_connectingCount {n : ℕ} (G : SimpleGraph (Fin n)) :
    connCount G = connectingCount G := rfl

noncomputable def splitOn {V : Type*} (G : SimpleGraph V) (a b : V) : Set (SimpleGraph V) :=
  {H | H ≤ G ∧ (∀ x, H.Reachable a x ∨ H.Reachable b x) ∧ ¬ H.Reachable a b}

lemma all_subgraphs_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    {H : SimpleGraph V | H ≤ G}.ncard = 2 ^ G.edgeSet.ncard := by
  rw [← Set.ncard_powerset G.edgeSet]
  apply Set.ncard_congr (fun K _ => K.edgeSet)
  · exact fun _ h => edgeSet_mono h
  · exact fun _ _ _ _ h => edgeSet_injective h
  · intro S h
    have hs : S ⊆ G.edgeSet := h
    have he : (fromEdgeSet S).edgeSet = S := by
      rw [edgeSet_fromEdgeSet]
      exact Set.ext fun _ =>
        ⟨fun ha => ha.1, fun ha => ⟨ha, G.not_isDiag_of_mem_edgeSet (hs ha)⟩⟩
    refine ⟨fromEdgeSet S, ?_, he⟩
    exact edgeSet_subset_edgeSet.mp (he.symm ▸ hs : (fromEdgeSet S).edgeSet ⊆ G.edgeSet)

lemma connCount_le_all {V : Type*} [Fintype V] (G : SimpleGraph V) :
    connCount G ≤ 2 ^ G.edgeSet.ncard := by
  rw [← all_subgraphs_card G]
  exact Set.ncard_le_ncard (fun _ h => h.1) (Set.toFinite _)

lemma connCount_lt_all {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h2 : 2 ≤ Fintype.card V) : connCount G < 2 ^ G.edgeSet.ncard := by
  rw [← all_subgraphs_card G]
  apply Set.ncard_lt_ncard _ (Set.toFinite _)
  refine ⟨fun _ h => h.1, fun hsub => ?_⟩
  have hmem : (⊥ : SimpleGraph V) ∈ {H : SimpleGraph V | H ≤ G} := fun _ _ h => False.elim h
  have hbot : (⊥ : SimpleGraph V) ≤ G ∧ (⊥ : SimpleGraph V).Connected := hsub hmem
  obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
  obtain ⟨w⟩ := hbot.2 u v
  cases w with
  | nil => exact huv rfl
  | cons hadj _ => exact hadj

lemma conn_add_split_le_all {V : Type*} [Fintype V] (G : SimpleGraph V) (a b : V) :
    connCount G + (splitOn G a b).ncard ≤ 2 ^ G.edgeSet.ncard := by
  unfold connCount
  have hdisj : Disjoint {H : SimpleGraph V | H ≤ G ∧ H.Connected} (splitOn G a b) :=
    Set.disjoint_left.mpr fun _ hc hs => hs.2.2 (hc.2 a b)
  rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), ← all_subgraphs_card G]
  exact Set.ncard_le_ncard (fun H h => h.elim (fun hc => hc.1) (fun hs => hs.1)) (Set.toFinite _)

lemma conn_add_split_lt_all {V : Type*} [Fintype V] (G : SimpleGraph V) (a b z : V)
    (hza : z ≠ a) (hzb : z ≠ b) :
    connCount G + (splitOn G a b).ncard < 2 ^ G.edgeSet.ncard := by
  unfold connCount
  have hdisj : Disjoint {H : SimpleGraph V | H ≤ G ∧ H.Connected} (splitOn G a b) :=
    Set.disjoint_left.mpr fun _ hc hs => hs.2.2 (hc.2 a b)
  rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), ← all_subgraphs_card G]
  apply Set.ncard_lt_ncard _ (Set.toFinite _)
  refine ⟨fun H h => h.elim (fun hc => hc.1) (fun hs => hs.1), fun hsub => ?_⟩
  have hmem := hsub (show (⊥ : SimpleGraph V) ∈ {H : SimpleGraph V | H ≤ G} from
    fun _ _ h => False.elim h)
  have hreach_bot : ∀ x y : V, (⊥ : SimpleGraph V).Reachable x y → x = y := by
    intro x y ⟨w⟩
    cases w with
    | nil => rfl
    | cons hadj _ => exact False.elim hadj
  rcases hmem with ⟨_, hc⟩ | ⟨_, htouch, _⟩
  · exact hza (hreach_bot z a (hc z a))
  · rcases htouch z with h | h
    · exact hza (hreach_bot a z h).symm
    · exact hzb (hreach_bot b z h).symm

private lemma card_finset_set {n : ℕ} (A : Finset (Fin n)) :
    Fintype.card (A : Set (Fin n)) = A.card :=
  Fintype.card_of_subtype A (fun _ => Iff.rfl)

private lemma connCount_eq_of_eq_set {n : ℕ} {G : SimpleGraph (Fin n)}
    {S T : Set (Fin n)} (hST : S = T) :
    connCount (G.induce S) = connCount (G.induce T) := by
  subst hST; rfl

private lemma edge_ncard_eq_of_eq_set {n : ℕ} {G : SimpleGraph (Fin n)}
    {S T : Set (Fin n)} (hST : S = T) :
    (G.induce S).edgeSet.ncard = (G.induce T).edgeSet.ncard := by
  subst hST; rfl

private lemma two_mul_connCount_le_of_card_le_three {V : Type*} [Fintype V]
    (G : SimpleGraph V) (h2 : 2 ≤ Fintype.card V) (h3 : Fintype.card V ≤ 3) :
    2 * connCount G ≤ 2 ^ G.edgeSet.ncard := by
  have hcases : Fintype.card V = 2 ∨ Fintype.card V = 3 := by omega
  rcases hcases with hc2 | hc3
  · have hlt := connCount_lt_all G h2
    have hm : G.edgeSet.ncard ≤ 1 := by
      have hle := Set.ncard_le_ncard (edgeSet_mono (le_top : G ≤ ⊤)) (Set.toFinite _)
      have htop : (⊤ : SimpleGraph V).edgeSet.ncard = 1 := by
        have hsum := (⊤ : SimpleGraph V).sum_degrees_eq_twice_card_edges
        have hd : ∀ v : V, (⊤ : SimpleGraph V).degree v = 1 := by
          intro v
          rw [← card_neighborFinset_eq_degree]
          have : (⊤ : SimpleGraph V).neighborFinset v = univ.erase v := by
            ext u; simp [ne_comm]
          rw [this, card_erase_of_mem (mem_univ v), card_univ, hc2]
        simp only [hd, sum_const, card_univ, hc2, smul_eq_mul, mul_one,
          edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hsum
        omega
      omega
    have hm01 : G.edgeSet.ncard = 0 ∨ G.edgeSet.ncard = 1 := by omega
    rcases hm01 with h0 | h1
    · rw [h0] at hlt ⊢; omega
    · rw [h1] at hlt ⊢; omega
  · have hm_le : G.edgeSet.ncard ≤ 3 := by
      have hle := Set.ncard_le_ncard (edgeSet_mono (le_top : G ≤ ⊤)) (Set.toFinite _)
      have htop : (⊤ : SimpleGraph V).edgeSet.ncard = 3 := by
        have hsum := (⊤ : SimpleGraph V).sum_degrees_eq_twice_card_edges
        have hd : ∀ v : V, (⊤ : SimpleGraph V).degree v = 2 := by
          intro v
          rw [← card_neighborFinset_eq_degree]
          have : (⊤ : SimpleGraph V).neighborFinset v = univ.erase v := by
            ext u; simp [ne_comm]
          rw [this, card_erase_of_mem (mem_univ v), card_univ, hc3]
        simp only [hd, sum_const, card_univ, hc3, smul_eq_mul,
          edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hsum
        omega
      omega
    have hconn_edges : ∀ H : SimpleGraph V, H.Connected → 2 ≤ H.edgeSet.ncard := by
      intro H hH
      have hsum := H.sum_degrees_eq_twice_card_edges
      rw [edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hsum
      have hdeg_pos : ∀ v : V, 1 ≤ H.degree v := by
        intro v
        obtain ⟨u, huv⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) v
        obtain ⟨w⟩ := hH v u
        have hstep : ∀ {a b : V} (_ : H.Walk a b), a ≠ b → ∃ x, H.Adj a x := by
          intro a b wp hab
          cases wp with
          | nil => exact (hab rfl).elim
          | cons hadj _ => exact ⟨_, hadj⟩
        obtain ⟨x, hx⟩ := hstep w huv.symm
        rw [← card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨x, (mem_neighborFinset _ _ _).mpr hx⟩
      have hge3 : 3 ≤ ∑ v : V, H.degree v := by
        calc
          3 = ∑ _v : V, 1 := by rw [sum_const, card_univ, hc3, smul_eq_mul, mul_one]
          _ ≤ ∑ v : V, H.degree v := Finset.sum_le_sum (fun v _ => hdeg_pos v)
      omega
    by_cases hm0 : G.edgeSet.ncard ≤ 1
    · have hempty : {H : SimpleGraph V | H ≤ G ∧ H.Connected} = ∅ := by
        ext H; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hHG, hc⟩
        have h1 := hconn_edges H hc
        have h2 := Set.ncard_le_ncard (edgeSet_mono hHG) (Set.toFinite _)
        omega
      unfold connCount; rw [hempty, Set.ncard_empty, mul_zero]; exact Nat.zero_le _
    · by_cases hm2 : G.edgeSet.ncard = 2
      · have hsub : {H : SimpleGraph V | H ≤ G ∧ H.Connected} ⊆ {G} := by
          intro H ⟨hHG, hc⟩
          have h1 := hconn_edges H hc
          have heq := Set.eq_of_subset_of_ncard_le (edgeSet_mono hHG) (by omega) (Set.toFinite _)
          exact edgeSet_injective heq
        have hle1 : connCount G ≤ 1 := by
          calc
            connCount G ≤ ({G} : Set (SimpleGraph V)).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
            _ = 1 := Set.ncard_singleton G
        rw [hm2]; omega
      · have hm3 : G.edgeSet.ncard = 3 := by omega
        let D : Set (SimpleGraph V) :=
          {⊥} ∪ (fun e => fromEdgeSet {e}) '' G.edgeSet
        have hsingle : ∀ e ∈ G.edgeSet, (fromEdgeSet {e}).edgeSet = {e} := by
          intro e he
          rw [edgeSet_fromEdgeSet]
          exact Set.ext fun e' =>
            ⟨fun h => h.1, fun h => ⟨h, h ▸ G.not_isDiag_of_mem_edgeSet he⟩⟩
        have hD_sub : D ⊆ {H : SimpleGraph V | H ≤ G ∧ ¬ H.Connected} := by
          rintro H (rfl | ⟨e, he, rfl⟩)
          · refine ⟨bot_le, fun hc => ?_⟩
            have := hconn_edges ⊥ hc
            simp only [edgeSet_bot, Set.ncard_empty] at this
            omega
          · have hed := hsingle e he
            refine ⟨edgeSet_subset_edgeSet.mp (by rw [hed]; exact Set.singleton_subset_iff.mpr he),
              fun hc => ?_⟩
            have := hconn_edges (fromEdgeSet {e}) hc
            rw [hed, Set.ncard_singleton] at this
            omega
        have hbot_not_img : (⊥ : SimpleGraph V) ∉ (fun e => fromEdgeSet {e}) '' G.edgeSet := by
          rintro ⟨e, he, heq⟩
          dsimp only at heq
          have hed := hsingle e he
          rw [heq, edgeSet_bot] at hed
          exact Set.singleton_ne_empty e hed.symm
        have hinj_img : Set.InjOn (fun e : Sym2 V => fromEdgeSet {e}) G.edgeSet := by
          intro e₁ h₁ e₂ h₂ heq
          dsimp only at heq
          have hset : ({e₁} : Set (Sym2 V)) = {e₂} := by
            rw [← hsingle e₁ h₁, ← hsingle e₂ h₂, heq]
          exact Set.singleton_injective hset
        have hD_card : D.ncard = 4 := by
          rw [Set.ncard_union_eq (Set.disjoint_singleton_left.mpr hbot_not_img)
            (Set.toFinite _) (Set.toFinite _), Set.ncard_singleton,
            Set.InjOn.ncard_image hinj_img, hm3]
        have hdisj : Disjoint {H : SimpleGraph V | H ≤ G ∧ H.Connected}
            {H : SimpleGraph V | H ≤ G ∧ ¬ H.Connected} :=
          Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
        have hunion : {H : SimpleGraph V | H ≤ G ∧ H.Connected} ∪
            {H : SimpleGraph V | H ≤ G ∧ ¬ H.Connected} = {H : SimpleGraph V | H ≤ G} := by
          ext H; simp only [Set.mem_union, Set.mem_ofPred_eq]
          exact ⟨fun h => h.elim And.left And.left, fun h => by
            by_cases hc : H.Connected
            · exact Or.inl ⟨h, hc⟩
            · exact Or.inr ⟨h, hc⟩⟩
        have hsum_all : connCount G + {H : SimpleGraph V | H ≤ G ∧ ¬ H.Connected}.ncard = 8 := by
          rw [connCount, ← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
            hunion, all_subgraphs_card, hm3]
          decide
        have hdisc_ge : 4 ≤ {H : SimpleGraph V | H ≤ G ∧ ¬ H.Connected}.ncard := by
          rw [← hD_card]; exact Set.ncard_le_ncard hD_sub (Set.toFinite _)
        rw [hm3]; omega

private lemma propagate_on {V : Type*} {G : SimpleGraph V} (hc : G.Connected)
    (P : V → Prop) (hP : ∀ x y, G.Adj x y → (P x ↔ P y)) (x y : V) : P x ↔ P y := by
  obtain ⟨w⟩ := hc x y
  induction w with
  | nil => exact Iff.rfl
  | cons he _ ih => exact (hP _ _ he).trans ih

/-! ### Part 1: 2-connectedness (no cut-vertex) -/

/-- Every half-connected graph on `n ≥ 3` vertices is 2-connected (has no cut-vertex). -/
theorem half_no_cut_vertex {n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 3 ≤ n) (hhalf : IsHalfConnected G) (v : Fin n) :
    (G.induce ({v}ᶜ : Set (Fin n))).Connected := by
  by_contra hdisc
  let S : Set (Fin n) := {v}ᶜ
  let Gv := G.induce S
  have hS_ne : ∃ x : Fin n, x ≠ v := by
    by_cases hv : v.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; simp_all⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; simp_all⟩
  obtain ⟨x0, hx0⟩ := hS_ne
  let A : Set (Fin n) := {x | ∃ hx : x ≠ v, Gv.Reachable ⟨x0, hx0⟩ ⟨x, hx⟩}
  let B : Set (Fin n) := {x | x ≠ v ∧ x ∉ A}
  have hx0A : x0 ∈ A := ⟨hx0, Reachable.refl _⟩
  have hB_ne : ∃ y0 : Fin n, y0 ∈ B := by
    by_contra hnone
    push Not at hnone
    apply hdisc
    rw [connected_iff_exists_forall_reachable]
    refine ⟨⟨x0, hx0⟩, fun ⟨z, hz⟩ => ?_⟩
    by_contra hnr
    exact hnone z ⟨hz, fun ⟨_, hr⟩ => hnr hr⟩
  obtain ⟨y0, hy0v, hy0A⟩ := hB_ne
  have hno_AB : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
    rintro a ⟨hav, ha⟩ b ⟨hbv, hb⟩ hab
    exact hb ⟨hbv, ha.trans (SimpleGraph.Adj.reachable (G := Gv) (u := ⟨a, hav⟩) (v := ⟨b, hbv⟩) hab)⟩
  let S1 : Finset (Fin n) := univ.filter (fun x => x = v ∨ x ∈ A)
  let S2 : Finset (Fin n) := univ.filter (fun x => x = v ∨ x ∈ B)
  have hS1_card : 2 ≤ S1.card := by
    have hsub : ({v, x0} : Finset (Fin n)) ⊆ S1 := by
      intro z hz; rcases mem_insert.mp hz with rfl | hz
      · exact mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩
      · rw [mem_singleton.mp hz]; exact mem_filter.mpr ⟨mem_univ _, Or.inr hx0A⟩
    have hpair : ({v, x0} : Finset (Fin n)).card = 2 := card_pair hx0.symm
    exact hpair ▸ card_le_card hsub
  have hS2_card : 2 ≤ S2.card := by
    have hsub : ({v, y0} : Finset (Fin n)) ⊆ S2 := by
      intro z hz; rcases mem_insert.mp hz with rfl | hz
      · exact mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩
      · rw [mem_singleton.mp hz]; exact mem_filter.mpr ⟨mem_univ _, Or.inr ⟨hy0v, hy0A⟩⟩
    have hpair : ({v, y0} : Finset (Fin n)).card = 2 := card_pair hy0v.symm
    exact hpair ▸ card_le_card hsub
  let e1 : Fin S1.card ≃ S1 := S1.equivFin.symm
  let e2 : Fin S2.card ≃ S2 := S2.equivFin.symm
  let f : Fin S1.card ↪ Fin n := ⟨fun i => (e1 i).val, fun i j h => e1.injective (Subtype.ext h)⟩
  let g : Fin S2.card ↪ Fin n := ⟨fun j => (e2 j).val, fun i j h => e2.injective (Subtype.ext h)⟩
  let a : Fin S1.card := e1.symm ⟨v, mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩⟩
  let c : Fin S2.card := e2.symm ⟨v, mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩⟩
  have hfa : f a = v := congrArg Subtype.val (e1.apply_symm_apply _)
  have hgc : g c = v := congrArg Subtype.val (e2.apply_symm_apply _)
  have hframe : Join.Frame f g a a c c :=
    { source := hfa.trans hgc.symm
      target := hfa.trans hgc.symm
      meet := by
        intro i j hij
        have h1 : f i = v ∨ f i ∈ A := (mem_filter.mp (e1 i).property).2
        have h2 : g j = v ∨ g j ∈ B := (mem_filter.mp (e2 j).property).2
        rw [← hij] at h2
        rcases h1 with h1 | h1
        · exact Or.inl ⟨f.injective (h1.trans hfa.symm),
            g.injective ((hij.symm.trans h1).trans hgc.symm)⟩
        · rcases h2 with h2 | h2
          · exact (h1.1 h2).elim
          · exact (h2.2 h1).elim
      cover := by
        intro z
        by_cases hzv : z = v
        · exact Or.inl ⟨a, hfa.trans hzv.symm⟩
        · by_cases hzA : z ∈ A
          · exact Or.inl ⟨e1.symm ⟨z, mem_filter.mpr ⟨mem_univ _, Or.inr hzA⟩⟩,
              congrArg Subtype.val (e1.apply_symm_apply _)⟩
          · exact Or.inr ⟨e2.symm ⟨z, mem_filter.mpr ⟨mem_univ _, Or.inr ⟨hzv, hzA⟩⟩⟩,
              congrArg Subtype.val (e2.apply_symm_apply _)⟩ }
  let H1 : SimpleGraph (Fin S1.card) := G.comap f
  let H2 : SimpleGraph (Fin S2.card) := G.comap g
  have hG_eq : G = H1.map f ⊔ H2.map g := by
    ext x y
    rw [sup_adj, SimpleGraph.map_adj f, SimpleGraph.map_adj g]
    constructor
    · intro hxy
      rcases hframe.cover x with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases hframe.cover y with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact Or.inl ⟨i, j, hxy, rfl, rfl⟩
      · have h1 := (mem_filter.mp (e1 i).property).2
        have h2 := (mem_filter.mp (e2 j).property).2
        rcases h1 with h1 | h1
        · exact Or.inr ⟨c, j, by change G.Adj (g c) (g j); rwa [hgc, ← h1], hgc.trans h1.symm, rfl⟩
        · rcases h2 with h2 | h2
          · exact Or.inl ⟨i, a, by change G.Adj (f i) (f a); rwa [hfa, ← h2], rfl, hfa.trans h2.symm⟩
          · exact (hno_AB _ h1 _ h2 hxy).elim
      · have h1 := (mem_filter.mp (e2 i).property).2
        have h2 := (mem_filter.mp (e1 j).property).2
        rcases h1 with h1 | h1
        · exact Or.inl ⟨a, j, by change G.Adj (f a) (f j); rwa [hfa, ← h1], hfa.trans h1.symm, rfl⟩
        · rcases h2 with h2 | h2
          · exact Or.inr ⟨i, c, by change G.Adj (g i) (g c); rwa [hgc, ← h2], rfl, hgc.trans h2.symm⟩
          · exact (hno_AB _ h2 _ h1 hxy.symm).elim
      · exact Or.inr ⟨i, j, hxy, rfl, rfl⟩
    · rintro (⟨i, j, hxy, rfl, rfl⟩ | ⟨i, j, hxy, rfl, rfl⟩)
      · exact hxy
      · exact hxy
  have hdisj : Disjoint (H1.map f) (H2.map g) :=
    Join.frame_disjoint hframe H1 (fun h => h.ne rfl)
  have htot := Join.joined_total hdisj
  have hcnt := Join.joined_counts hframe hdisj
  have hsplit1 : Join.splitSet H1 a a = ∅ := by
    ext K; simp only [Join.splitSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, hnr⟩; exact hnr (Reachable.refl _)
  have hwired1 : Join.wired H1 a a = {K : SimpleGraph (Fin S1.card) | K ≤ H1 ∧ K.Connected} := by
    ext K; simp only [Join.wired, Join.touches, or_self, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hK, hr⟩; exact ⟨hK, (connected_iff_exists_forall_reachable K).mpr ⟨a, hr⟩⟩
    · rintro ⟨hK, hc⟩; exact ⟨hK, fun i => hc a i⟩
  have hwired2 : Join.wired H2 c c = {K : SimpleGraph (Fin S2.card) | K ≤ H2 ∧ K.Connected} := by
    ext K; simp only [Join.wired, Join.touches, or_self, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hK, hr⟩; exact ⟨hK, (connected_iff_exists_forall_reachable K).mpr ⟨c, hr⟩⟩
    · rintro ⟨hK, hc⟩; exact ⟨hK, fun i => hc c i⟩
  rw [hsplit1, Set.ncard_empty, zero_mul, add_zero, hwired1, hwired2, ← hG_eq] at hcnt
  rw [← hG_eq] at htot
  have h1_lt : connectingCount H1 < 2 ^ H1.edgeSet.ncard := by
    rw [← connCount_eq_connectingCount]
    exact connCount_lt_all H1 (by simpa only [Fintype.card_fin] using hS1_card)
  have h2_lt : connectingCount H2 < 2 ^ H2.edgeSet.ncard := by
    rw [← connCount_eq_connectingCount]
    exact connCount_lt_all H2 (by simpa only [Fintype.card_fin] using hS2_card)
  have heq_mul : 2 * (connectingCount H1 * connectingCount H2) =
      2 ^ (H1.edgeSet.ncard + H2.edgeSet.ncard) := by
    rw [pow_add, ← htot, ← hhalf, hcnt]; rfl
  have hdvd1 : connectingCount H1 ∣ 2 ^ (H1.edgeSet.ncard + H2.edgeSet.ncard) :=
    ⟨2 * connectingCount H2, by linarith⟩
  have hdvd2 : connectingCount H2 ∣ 2 ^ (H1.edgeSet.ncard + H2.edgeSet.ncard) :=
    ⟨2 * connectingCount H1, by linarith⟩
  obtain ⟨t1, _, ht1⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd1
  obtain ⟨t2, _, ht2⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd2
  rw [ht1] at heq_mul h1_lt
  rw [ht2] at heq_mul h2_lt
  have h1e : t1 < H1.edgeSet.ncard := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h1_lt
  have h2e : t2 < H2.edgeSet.ncard := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2_lt
  have hsum : 1 + t1 + t2 = H1.edgeSet.ncard + H2.edgeSet.ncard := by
    have : 2 ^ (1 + t1 + t2) = 2 ^ (H1.edgeSet.ncard + H2.edgeSet.ncard) := by
      rw [pow_add, pow_add, pow_one, mul_assoc]; exact heq_mul
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) this
  omega

/-! ### Bipartition edge-cut decomposition -/

def cutEdges {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Set (Sym2 (Fin n)) :=
  {e ∈ G.edgeSet | (∃ a ∈ A, a ∈ e) ∧ (∃ b ∈ Aᶜ, b ∈ e)}

private lemma edge_in_A_card {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    (G.induce (A : Set (Fin n))).edgeSet.ncard =
      {e ∈ G.edgeSet | ∀ u ∈ e, u ∈ A}.ncard := by
  refine Set.ncard_congr (fun e _ => e.map Subtype.val) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hxy : G.Adj x.val y.val := (mem_edgeSet _).mp he
      refine ⟨(mem_edgeSet _).mpr hxy, fun u hu => ?_⟩
      rcases Sym2.mem_iff.mp hu with rfl | rfl
      · exact x.property
      · exact y.property
  · intro e₁ e₂ _ _ heq
    exact Sym2.map.injective Subtype.val_injective heq
  · intro e ⟨he, hall⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hx : x ∈ A := hall x (Sym2.mem_mk_left _ _)
      have hy : y ∈ A := hall y (Sym2.mem_mk_right _ _)
      exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), (mem_edgeSet _).mpr ((mem_edgeSet _).mp he), rfl⟩

private lemma bipartition_edge_card {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    G.edgeSet.ncard =
      (G.induce (A : Set (Fin n))).edgeSet.ncard +
      (G.induce ((Aᶜ : Finset (Fin n)) : Set (Fin n))).edgeSet.ncard +
      (cutEdges G A).ncard := by
  let EA := {e ∈ G.edgeSet | ∀ u ∈ e, u ∈ A}
  let EB := {e ∈ G.edgeSet | ∀ u ∈ e, u ∈ Aᶜ}
  have hunion : G.edgeSet = (EA ∪ EB) ∪ cutEdges G A := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [EA, EB, cutEdges, Set.mem_union, Set.mem_ofPred_eq, mem_compl]
      constructor
      · intro he
        by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
        · left; left; exact ⟨he, fun u hu => by rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption⟩
        · right; exact ⟨he, ⟨x, hx, Sym2.mem_mk_left _ _⟩, ⟨y, hy, Sym2.mem_mk_right _ _⟩⟩
        · right; exact ⟨he, ⟨y, hy, Sym2.mem_mk_right _ _⟩, ⟨x, hx, Sym2.mem_mk_left _ _⟩⟩
        · left; right; exact ⟨he, fun u hu => by rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption⟩
      · rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he
  have hdAB : Disjoint EA EB :=
    Set.disjoint_left.mpr fun e h1 h2 => by
      induction e using Sym2.inductionOn with
      | _ x _ => exact (mem_compl.mp (h2.2 x (Sym2.mem_mk_left _ _))) (h1.2 x (Sym2.mem_mk_left _ _))
  have hdC : Disjoint (EA ∪ EB) (cutEdges G A) :=
    Set.disjoint_left.mpr fun e h1 h2 => by
      rcases h1 with hA | hB
      · obtain ⟨b, hb, hbe⟩ := h2.2.2
        exact (mem_compl.mp hb) (hA.2 b hbe)
      · obtain ⟨a, ha, hae⟩ := h2.2.1
        exact (mem_compl.mp (hB.2 a hae)) ha
  rw [hunion, Set.ncard_union_eq hdC (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq hdAB (Set.toFinite _) (Set.toFinite _),
    ← edge_in_A_card G A, ← edge_in_A_card G Aᶜ]

private def glueCut {n : ℕ} (A : Finset (Fin n))
    (H1 : SimpleGraph (A : Set (Fin n))) (H2 : SimpleGraph ((Aᶜ : Finset (Fin n)) : Set (Fin n)))
    (F : Set (Sym2 (Fin n))) : SimpleGraph (Fin n) where
  Adj x y :=
    if hx : x ∈ A then
      if hy : y ∈ A then H1.Adj ⟨x, hx⟩ ⟨y, hy⟩ else s(x, y) ∈ F
    else
      if hy : y ∈ A then s(x, y) ∈ F else H2.Adj ⟨x, mem_compl.mpr hx⟩ ⟨y, mem_compl.mpr hy⟩
  symm := ⟨by
    intro x y h
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
      simp only [hx, hy, ↓reduceDIte] at h ⊢
    · exact h.symm
    · rwa [Sym2.eq_swap]
    · rwa [Sym2.eq_swap]
    · exact h.symm⟩
  loopless := ⟨by
    intro x h
    by_cases hx : x ∈ A <;> simp only [hx, ↓reduceDIte] at h
    · exact h.ne rfl
    · exact h.ne rfl⟩

private lemma glueCut_adj_AA {n : ℕ} (A : Finset (Fin n))
    (H1 : SimpleGraph (A : Set (Fin n))) (H2 : SimpleGraph ((Aᶜ : Finset (Fin n)) : Set (Fin n)))
    (F : Set (Sym2 (Fin n))) (x y : (A : Set (Fin n))) :
    (glueCut A H1 H2 F).Adj x.val y.val ↔ H1.Adj x y := by
  dsimp only [glueCut]
  simp only [show x.val ∈ A from x.property, show y.val ∈ A from y.property, ↓reduceDIte]

private lemma glueCut_adj_BB {n : ℕ} (A : Finset (Fin n))
    (H1 : SimpleGraph (A : Set (Fin n))) (H2 : SimpleGraph ((Aᶜ : Finset (Fin n)) : Set (Fin n)))
    (F : Set (Sym2 (Fin n))) (x y : ((Aᶜ : Finset (Fin n)) : Set (Fin n))) :
    (glueCut A H1 H2 F).Adj x.val y.val ↔ H2.Adj x y := by
  dsimp only [glueCut]
  have hx : x.val ∉ A := mem_compl.mp x.property
  have hy : y.val ∉ A := mem_compl.mp y.property
  simp only [hx, hy, ↓reduceDIte]

private lemma glueCut_adj_AB {n : ℕ} (A : Finset (Fin n))
    (H1 : SimpleGraph (A : Set (Fin n))) (H2 : SimpleGraph ((Aᶜ : Finset (Fin n)) : Set (Fin n)))
    (F : Set (Sym2 (Fin n))) {x y : Fin n} (hx : x ∈ A) (hy : y ∈ Aᶜ) :
    (glueCut A H1 H2 F).Adj x y ↔ s(x, y) ∈ F := by
  dsimp only [glueCut]
  have hny : y ∉ A := mem_compl.mp hy
  simp only [hx, hny, ↓reduceDIte]

private lemma glueCut_le_iff {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (H1 : SimpleGraph (A : Set (Fin n))) (H2 : SimpleGraph ((Aᶜ : Finset (Fin n)) : Set (Fin n)))
    (F : Set (Sym2 (Fin n))) (hF : F ⊆ cutEdges G A) :
    glueCut A H1 H2 F ≤ G ↔
      H1 ≤ G.induce (A : Set (Fin n)) ∧ H2 ≤ G.induce ((Aᶜ : Finset (Fin n)) : Set (Fin n)) := by
  constructor
  · intro h
    refine ⟨fun x y hxy => h ((glueCut_adj_AA A H1 H2 F x y).mpr hxy),
            fun x y hxy => h ((glueCut_adj_BB A H1 H2 F x y).mpr hxy)⟩
  · rintro ⟨h1, h2⟩ x y hxy
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · exact h1 ((glueCut_adj_AA A H1 H2 F ⟨x, hx⟩ ⟨y, hy⟩).mp hxy)
    · exact (mem_edgeSet _).mp (hF ((glueCut_adj_AB A H1 H2 F hx (mem_compl.mpr hy)).mp hxy)).1
    · exact ((mem_edgeSet _).mp
        (hF ((glueCut_adj_AB A H1 H2 F hy (mem_compl.mpr hx)).mp hxy.symm)).1).symm
    · exact h2 ((glueCut_adj_BB A H1 H2 F ⟨x, mem_compl.mpr hx⟩ ⟨y, mem_compl.mpr hy⟩).mp hxy)

private lemma count_across_cut {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (P : SimpleGraph (Fin n) → Prop) :
    {H : SimpleGraph (Fin n) | H ≤ G ∧ P H}.ncard =
    {t : SimpleGraph (A : Set (Fin n)) ×
         SimpleGraph ((Aᶜ : Finset (Fin n)) : Set (Fin n)) × Set (Sym2 (Fin n)) |
      t.1 ≤ G.induce (A : Set (Fin n)) ∧
      t.2.1 ≤ G.induce ((Aᶜ : Finset (Fin n)) : Set (Fin n)) ∧
      t.2.2 ⊆ cutEdges G A ∧ P (glueCut A t.1 t.2.1 t.2.2)}.ncard := by
  symm
  refine Set.ncard_congr (fun t _ => glueCut A t.1 t.2.1 t.2.2) ?_ ?_ ?_
  · rintro ⟨H1, H2, F⟩ ⟨h1, h2, hF, hP⟩
    exact ⟨(glueCut_le_iff G A H1 H2 F hF).mpr ⟨h1, h2⟩, hP⟩
  · rintro ⟨H1, H2, F⟩ ⟨H1', H2', F'⟩ ⟨_, _, hF, _⟩ ⟨_, _, hF', _⟩ heq
    have hH1 : H1 = H1' := by
      ext x y; rw [← glueCut_adj_AA A H1 H2 F x y, ← glueCut_adj_AA A H1' H2' F' x y, heq]
    have hH2 : H2 = H2' := by
      ext x y; rw [← glueCut_adj_BB A H1 H2 F x y, ← glueCut_adj_BB A H1' H2' F' x y, heq]
    have hFeq : F = F' := by
      ext e
      induction e using Sym2.inductionOn with
      | _ x y =>
        have hmem_iff : ∀ (S S' : Set (Sym2 (Fin n))) (A1 A2 : SimpleGraph (A : Set (Fin n)))
            (B1 B2 : SimpleGraph ((Aᶜ : Finset (Fin n)) : Set (Fin n))),
            glueCut A A1 B1 S = glueCut A A2 B2 S' →
            S ⊆ cutEdges G A → s(x, y) ∈ S → s(x, y) ∈ S' := by
          intro S S' A1 A2 B1 B2 hgl hS hs
          have hc := hS hs
          obtain ⟨a, ha, hae⟩ := hc.2.1
          obtain ⟨b, hb, hbe⟩ := hc.2.2
          rcases Sym2.mem_iff.mp hae with rfl | rfl <;>
          rcases Sym2.mem_iff.mp hbe with rfl | rfl
          · exact ((mem_compl.mp hb) ha).elim
          · have hadj := (glueCut_adj_AB A A1 B1 S ha hb).mpr hs
            rw [hgl] at hadj; exact (glueCut_adj_AB A A2 B2 S' ha hb).mp hadj
          · have hadj := (glueCut_adj_AB A A1 B1 S ha hb).mpr (by rwa [Sym2.eq_swap])
            rw [hgl] at hadj
            have := (glueCut_adj_AB A A2 B2 S' ha hb).mp hadj
            rwa [Sym2.eq_swap] at this
          · exact ((mem_compl.mp hb) ha).elim
        exact ⟨hmem_iff F F' H1 H1' H2 H2' heq hF, hmem_iff F' F H1' H1 H2' H2 heq.symm hF'⟩
    exact Prod.ext hH1 (Prod.ext hH2 hFeq)
  · intro H ⟨hHG, hP⟩
    let H1 := H.induce (A : Set (Fin n))
    let H2 := H.induce ((Aᶜ : Finset (Fin n)) : Set (Fin n))
    let F := H.edgeSet ∩ cutEdges G A
    have hglue : glueCut A H1 H2 F = H := by
      ext x y
      by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
      · exact glueCut_adj_AA A H1 H2 F ⟨x, hx⟩ ⟨y, hy⟩
      · rw [glueCut_adj_AB A H1 H2 F hx (mem_compl.mpr hy)]
        exact ⟨fun h => (mem_edgeSet _).mp h.1, fun h =>
          ⟨(mem_edgeSet _).mpr h, (mem_edgeSet _).mpr (hHG h),
            ⟨x, hx, Sym2.mem_mk_left _ _⟩, ⟨y, mem_compl.mpr hy, Sym2.mem_mk_right _ _⟩⟩⟩
      · rw [adj_comm, glueCut_adj_AB A H1 H2 F hy (mem_compl.mpr hx), adj_comm]
        exact ⟨fun h => (mem_edgeSet _).mp h.1, fun h =>
          ⟨(mem_edgeSet _).mpr h, (mem_edgeSet _).mpr (hHG h),
            ⟨y, hy, Sym2.mem_mk_left _ _⟩, ⟨x, mem_compl.mpr hx, Sym2.mem_mk_right _ _⟩⟩⟩
      · exact glueCut_adj_BB A H1 H2 F ⟨x, mem_compl.mpr hx⟩ ⟨y, mem_compl.mpr hy⟩
    refine ⟨(H1, H2, F), ⟨fun _ _ h => hHG h, fun _ _ h => hHG h, Set.inter_subset_right, ?_⟩, hglue⟩
    rw [hglue]; exact hP

/-! ### Part 2: Bridgelessness and minimum degree `≥ 2` -/

private lemma cut_endpoints_eq {n : ℕ} {A : Finset (Fin n)} {x y a b : Fin n}
    (hx : x ∈ A) (_hy : y ∈ Aᶜ) (_ha : a ∈ A) (hb : b ∈ Aᶜ)
    (heq : s(x, y) = s(a, b)) : x = a ∧ y = b := by
  rcases Sym2.eq_iff.mp heq with h | ⟨h, _⟩
  · exact h
  · exact ((mem_compl.mp hb) (h ▸ hx)).elim

private lemma glueCut_one_connected_iff {n : ℕ} (A : Finset (Fin n))
    (H1 : SimpleGraph (A : Set (Fin n))) (H2 : SimpleGraph ((Aᶜ : Finset (Fin n)) : Set (Fin n)))
    (a b : Fin n) (ha : a ∈ A) (hb : b ∈ Aᶜ) (F : Set (Sym2 (Fin n)))
    (hF : F ⊆ {s(a, b)}) :
    (glueCut A H1 H2 F).Connected ↔ F = {s(a, b)} ∧ H1.Connected ∧ H2.Connected := by
  constructor
  · intro hc
    have hF_eq : F = {s(a, b)} := by
      by_contra hne
      have hFe : F = ∅ := by
        ext e; simp only [Set.mem_empty_iff_false, iff_false]
        intro he; apply hne
        exact Set.eq_singleton_iff_unique_mem.mpr
          ⟨Set.mem_singleton_iff.mp (hF he) ▸ he, fun e' he' => Set.mem_singleton_iff.mp (hF he')⟩
      have hprop := propagate_on hc (fun z => z ∈ A) (by
        intro x y hxy
        by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
        · simp [hx, hy]
        · have hf := (glueCut_adj_AB A H1 H2 F hx (mem_compl.mpr hy)).mp hxy
          rw [hFe] at hf; exact hf.elim
        · have hf := (glueCut_adj_AB A H1 H2 F hy (mem_compl.mpr hx)).mp hxy.symm
          rw [hFe] at hf; exact hf.elim
        · simp [hx, hy]) a b
      exact (mem_compl.mp hb) (hprop.mp ha)
    subst hF_eq
    have h1c : H1.Connected := by
      rw [connected_iff_exists_forall_reachable]
      refine ⟨⟨a, ha⟩, fun ⟨x, hx⟩ => ?_⟩
      let P : Fin n → Prop := fun z =>
        if hz : z ∈ A then H1.Reachable ⟨a, ha⟩ ⟨z, hz⟩ else True
      have hP : ∀ p q, (glueCut A H1 H2 {s(a, b)}).Adj p q → (P p ↔ P q) := by
        intro p q hpq
        by_cases hp : p ∈ A <;> by_cases hq : q ∈ A
        · simp only [P, hp, hq, ↓reduceDIte]
          have h1 := (glueCut_adj_AA A H1 H2 {s(a, b)} ⟨p, hp⟩ ⟨q, hq⟩).mp hpq
          exact ⟨fun h => h.trans h1.reachable, fun h => h.trans h1.symm.reachable⟩
        · have hf := Set.mem_singleton_iff.mp
            ((glueCut_adj_AB A H1 H2 {s(a, b)} hp (mem_compl.mpr hq)).mp hpq)
          obtain ⟨rfl, rfl⟩ := cut_endpoints_eq hp (mem_compl.mpr hq) ha hb hf
          simp only [P, hp, hq, ↓reduceDIte, iff_true]; exact Reachable.refl _
        · have hf := Set.mem_singleton_iff.mp
            ((glueCut_adj_AB A H1 H2 {s(a, b)} hq (mem_compl.mpr hp)).mp hpq.symm)
          obtain ⟨rfl, rfl⟩ := cut_endpoints_eq hq (mem_compl.mpr hp) ha hb hf
          simp only [P, hp, hq, ↓reduceDIte, true_iff]; exact Reachable.refl _
        · simp only [P, hp, hq, ↓reduceDIte]
      have h := (propagate_on hc P hP a x).mp (by simp [P, ha])
      dsimp only [P] at h
      have hx' : x ∈ A := hx
      rw [dif_pos hx'] at h
      exact h
    have h2c : H2.Connected := by
      rw [connected_iff_exists_forall_reachable]
      refine ⟨⟨b, hb⟩, fun ⟨y, hy⟩ => ?_⟩
      let P : Fin n → Prop := fun z =>
        if hz : z ∈ A then True else H2.Reachable ⟨b, hb⟩ ⟨z, mem_compl.mpr hz⟩
      have hP : ∀ p q, (glueCut A H1 H2 {s(a, b)}).Adj p q → (P p ↔ P q) := by
        intro p q hpq
        by_cases hp : p ∈ A <;> by_cases hq : q ∈ A
        · simp only [P, hp, hq, ↓reduceDIte]
        · have hf := Set.mem_singleton_iff.mp
            ((glueCut_adj_AB A H1 H2 {s(a, b)} hp (mem_compl.mpr hq)).mp hpq)
          obtain ⟨rfl, rfl⟩ := cut_endpoints_eq hp (mem_compl.mpr hq) ha hb hf
          simp only [P, hp, hq, ↓reduceDIte, true_iff]; exact Reachable.refl _
        · have hf := Set.mem_singleton_iff.mp
            ((glueCut_adj_AB A H1 H2 {s(a, b)} hq (mem_compl.mpr hp)).mp hpq.symm)
          obtain ⟨rfl, rfl⟩ := cut_endpoints_eq hq (mem_compl.mpr hp) ha hb hf
          simp only [P, hp, hq, ↓reduceDIte, iff_true]; exact Reachable.refl _
        · simp only [P, hp, hq, ↓reduceDIte]
          have h2 := (glueCut_adj_BB A H1 H2 {s(a, b)}
            ⟨p, mem_compl.mpr hp⟩ ⟨q, mem_compl.mpr hq⟩).mp hpq
          exact ⟨fun h => h.trans h2.reachable, fun h => h.trans h2.symm.reachable⟩
      have h := (propagate_on hc P hP b y).mp (by simp [P, mem_compl.mp hb])
      dsimp only [P] at h
      rw [dif_neg (mem_compl.mp hy)] at h
      exact h
    exact ⟨rfl, h1c, h2c⟩
  · rintro ⟨rfl, h1c, h2c⟩
    rw [connected_iff_exists_forall_reachable]
    refine ⟨a, fun z => ?_⟩
    have hab : (glueCut A H1 H2 {s(a, b)}).Adj a b :=
      (glueCut_adj_AB A H1 H2 {s(a, b)} ha hb).mpr rfl
    by_cases hz : z ∈ A
    · let φ : H1 →g glueCut A H1 H2 {s(a, b)} :=
        ⟨Subtype.val, fun {_ _} h => (glueCut_adj_AA A H1 H2 {s(a, b)} _ _).mpr h⟩
      exact (h1c ⟨a, ha⟩ ⟨z, hz⟩).map φ
    · let ψ : H2 →g glueCut A H1 H2 {s(a, b)} :=
        ⟨Subtype.val, fun {_ _} h => (glueCut_adj_BB A H1 H2 {s(a, b)} _ _).mpr h⟩
      exact hab.reachable.trans ((h2c ⟨b, hb⟩ ⟨z, mem_compl.mpr hz⟩).map ψ)

private lemma half_connected_graph_connected {n : ℕ} {G : SimpleGraph (Fin n)}
    (hhalf : IsHalfConnected G) : G.Connected := by
  have hpos : 0 < connectingCount G := by
    have := Nat.two_pow_pos G.edgeSet.ncard; unfold IsHalfConnected at hhalf; omega
  obtain ⟨H, hHG, hHc⟩ := Set.nonempty_of_ncard_ne_zero (by omega : connectingCount G ≠ 0)
  exact hHc.mono hHG

/-- Every half-connected graph on `n ≥ 3` vertices is bridgeless. -/
theorem half_no_bridge {n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 3 ≤ n) (hhalf : IsHalfConnected G) {e : Sym2 (Fin n)} (he : e ∈ G.edgeSet) :
    (G.deleteEdges {e}).Connected := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    by_contra hdisc
    let G' := G.deleteEdges {s(a, b)}
    let A : Finset (Fin n) := univ.filter (fun x => G'.Reachable a x)
    have ha : a ∈ A := mem_filter.mpr ⟨mem_univ _, Reachable.refl _⟩
    have hG_conn : G.Connected := half_connected_graph_connected hhalf
    have hb : b ∈ Aᶜ := by
      rw [mem_compl, mem_filter]
      rintro ⟨_, hba⟩
      apply hdisc
      rw [connected_iff_exists_forall_reachable]
      refine ⟨a, fun z => ?_⟩
      obtain ⟨w⟩ := hG_conn a z
      have hrepl : ∀ {u v : Fin n}, G.Walk u v → G'.Reachable u v := by
        intro u v wp
        induction wp with
        | nil => exact Reachable.refl _
        | @cons u m v hum _ ih =>
          by_cases hs : s(u, m) = s(a, b)
          · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hba.trans ih
            · exact hba.symm.trans ih
          · exact (show G'.Adj u m by rw [deleteEdges_adj]; exact ⟨hum, hs⟩).reachable.trans ih
      exact hrepl w
    have hcut : cutEdges G A = {s(a, b)} := by
      ext e'
      induction e' using Sym2.inductionOn with
      | _ x y =>
        simp only [cutEdges, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hxy, ⟨u, hu, hue⟩, ⟨v, hv, hve⟩⟩
          by_contra hne
          have hxy' : G'.Adj x y := by rw [deleteEdges_adj]; exact ⟨(mem_edgeSet _).mp hxy, hne⟩
          have hr : G'.Reachable x y := hxy'.reachable
          have hsame : x ∈ A ↔ y ∈ A := by
            simp only [A, mem_filter, mem_univ, true_and]
            exact ⟨fun h => h.trans hr, fun h => h.trans hr.symm⟩
          rcases Sym2.mem_iff.mp hue with rfl | rfl <;>
          rcases Sym2.mem_iff.mp hve with rfl | rfl
          · exact (mem_compl.mp hv) hu
          · exact (mem_compl.mp hv) (hsame.mp hu)
          · exact (mem_compl.mp hv) (hsame.mpr hu)
          · exact (mem_compl.mp hv) hu
        · intro heq
          rw [heq]
          exact ⟨he, ⟨a, ha, Sym2.mem_mk_left _ _⟩, ⟨b, hb, Sym2.mem_mk_right _ _⟩⟩
    let G1 := G.induce (A : Set (Fin n))
    let G2 := G.induce ((Aᶜ : Finset (Fin n)) : Set (Fin n))
    have hcc : connectingCount G = connCount G1 * connCount G2 := by
      unfold connectingCount
      rw [count_across_cut G A (fun H => H.Connected)]
      have heq_set :
          {t : SimpleGraph (A : Set (Fin n)) ×
               SimpleGraph ((Aᶜ : Finset (Fin n)) : Set (Fin n)) × Set (Sym2 (Fin n)) |
            t.1 ≤ G1 ∧ t.2.1 ≤ G2 ∧ t.2.2 ⊆ cutEdges G A ∧
            (glueCut A t.1 t.2.1 t.2.2).Connected} =
          {H1 | H1 ≤ G1 ∧ H1.Connected} ×ˢ
          ({H2 | H2 ≤ G2 ∧ H2.Connected} ×ˢ {({s(a, b)} : Set (Sym2 (Fin n)))}) := by
        ext ⟨H1, H2, F⟩
        simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff, hcut]
        constructor
        · rintro ⟨h1, h2, hF, hc⟩
          obtain ⟨rfl, hc1, hc2⟩ := (glueCut_one_connected_iff A H1 H2 a b ha hb F hF).mp hc
          exact ⟨⟨h1, hc1⟩, ⟨h2, hc2⟩, rfl⟩
        · rintro ⟨⟨h1, hc1⟩, ⟨h2, hc2⟩, rfl⟩
          exact ⟨h1, h2, Set.Subset.rfl,
            (glueCut_one_connected_iff A H1 H2 a b ha hb {s(a, b)} Set.Subset.rfl).mpr
              ⟨rfl, hc1, hc2⟩⟩
      rw [heq_set, Set.ncard_prod, Set.ncard_prod, Set.ncard_singleton, mul_one]; rfl
    have hedge : G.edgeSet.ncard = G1.edgeSet.ncard + G2.edgeSet.ncard + 1 := by
      rw [bipartition_edge_card G A, hcut, Set.ncard_singleton]
    have hmul : connCount G1 * connCount G2 = 2 ^ G1.edgeSet.ncard * 2 ^ G2.edgeSet.ncard := by
      unfold IsHalfConnected at hhalf
      rw [hcc, hedge, pow_add, pow_add, pow_one] at hhalf
      omega
    have hle1 := connCount_le_all G1
    have hle2 := connCount_le_all G2
    have hcards : A.card + Aᶜ.card = n := by
      simpa only [Fintype.card_fin] using Finset.card_add_card_compl A
    by_cases hA2 : 2 ≤ A.card
    · have hlt := connCount_lt_all G1 (by rw [card_finset_set]; exact hA2)
      nlinarith [Nat.two_pow_pos G2.edgeSet.ncard]
    · have hB2 : 2 ≤ Aᶜ.card := by omega
      have hlt := connCount_lt_all G2 (by rw [card_finset_set]; exact hB2)
      nlinarith [Nat.two_pow_pos G1.edgeSet.ncard]

/-- Every vertex of a half-connected graph on `n ≥ 3` vertices has degree at least `2`. -/
theorem half_min_deg_ge_two {n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 3 ≤ n) (hhalf : IsHalfConnected G) (v : Fin n) : 2 ≤ G.degree v := by
  have hG_conn := half_connected_graph_connected hhalf
  have hpos_deg : 1 ≤ G.degree v := by
    let u : Fin n := if v.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hne : v ≠ u := by
      intro he; have hv : v.val = u.val := congrArg Fin.val he
      by_cases h0 : v.val = 0
      · have : u.val = 1 := by simp [u, h0]
        omega
      · have : u.val = 0 := by simp [u, h0]
        omega
    obtain ⟨w⟩ := hG_conn v u
    have hstep : ∀ {p q : Fin n} (_ : G.Walk p q), p ≠ q → ∃ x, G.Adj p x := by
      intro p q wp hpq; cases wp with
      | nil => exact (hpq rfl).elim
      | cons h _ => exact ⟨_, h⟩
    obtain ⟨x, hx⟩ := hstep w hne
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨x, (mem_neighborFinset _ _ _).mpr hx⟩
  by_contra hlt
  have hdeg1 : G.degree v = 1 := by omega
  rw [← card_neighborFinset_eq_degree] at hdeg1
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hdeg1
  have hvw : G.Adj v w := (mem_neighborFinset _ _ _).mp (hw.symm ▸ mem_singleton_self w)
  have hc := half_no_bridge hn hhalf ((mem_edgeSet _).mpr hvw)
  obtain ⟨p⟩ := hc v w
  have hv_iso : ∀ x, ¬ (G.deleteEdges {s(v, w)}).Adj v x := by
    intro x hx
    rw [deleteEdges_adj] at hx
    have hxw : x = w := mem_singleton.mp (hw ▸ (mem_neighborFinset _ _ _).mpr hx.1)
    subst hxw
    exact hx.2 rfl
  cases p with
  | nil => exact hvw.ne rfl
  | cons h _ => exact hv_iso _ h

/-! ### Part 3: Exact 2-edge-cut formula and bounds -/

private lemma glueCut_pair_connected_iff {n : ℕ} (A : Finset (Fin n))
    (H1 : SimpleGraph (A : Set (Fin n))) (H2 : SimpleGraph ((Aᶜ : Finset (Fin n)) : Set (Fin n)))
    (a1 a2 b1 b2 : Fin n) (ha1 : a1 ∈ A) (ha2 : a2 ∈ A) (hb1 : b1 ∈ Aᶜ) (hb2 : b2 ∈ Aᶜ) :
    (glueCut A H1 H2 {s(a1, b1), s(a2, b2)}).Connected ↔
      (∀ x, H1.Reachable ⟨a1, ha1⟩ x ∨ H1.Reachable ⟨a2, ha2⟩ x) ∧
      (∀ y, H2.Reachable ⟨b1, hb1⟩ y ∨ H2.Reachable ⟨b2, hb2⟩ y) ∧
      (H1.Reachable ⟨a1, ha1⟩ ⟨a2, ha2⟩ ∨ H2.Reachable ⟨b1, hb1⟩ ⟨b2, hb2⟩) := by
  let F : Set (Sym2 (Fin n)) := {s(a1, b1), s(a2, b2)}
  let H := glueCut A H1 H2 F
  have hmem_pair : ∀ {p q : Fin n}, p ∈ A → q ∈ Aᶜ → H.Adj p q →
      (p = a1 ∧ q = b1) ∨ (p = a2 ∧ q = b2) := by
    intro p q hp hq hpq
    rcases (glueCut_adj_AB A H1 H2 F hp hq).mp hpq with h | h
    · exact Or.inl (cut_endpoints_eq hp hq ha1 hb1 h)
    · exact Or.inr (cut_endpoints_eq hp hq ha2 hb2 h)
  constructor
  · intro hc
    have ht1 : ∀ x, H1.Reachable ⟨a1, ha1⟩ x ∨ H1.Reachable ⟨a2, ha2⟩ x := by
      let P : Fin n → Prop := fun z =>
        if hz : z ∈ A then H1.Reachable ⟨a1, ha1⟩ ⟨z, hz⟩ ∨ H1.Reachable ⟨a2, ha2⟩ ⟨z, hz⟩ else True
      have hP : ∀ p q, H.Adj p q → (P p ↔ P q) := by
        intro p q hpq
        by_cases hp : p ∈ A <;> by_cases hq : q ∈ A
        · simp only [P, hp, hq, ↓reduceDIte]
          have h1 := (glueCut_adj_AA A H1 H2 F ⟨p, hp⟩ ⟨q, hq⟩).mp hpq
          exact or_congr ⟨fun h => h.trans h1.reachable, fun h => h.trans h1.symm.reachable⟩
            ⟨fun h => h.trans h1.reachable, fun h => h.trans h1.symm.reachable⟩
        · simp only [P, hp, hq, ↓reduceDIte, iff_true]
          rcases hmem_pair hp (mem_compl.mpr hq) hpq with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Or.inl (Reachable.refl _)
          · exact Or.inr (Reachable.refl _)
        · simp only [P, hp, hq, ↓reduceDIte, true_iff]
          rcases hmem_pair hq (mem_compl.mpr hp) hpq.symm with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Or.inl (Reachable.refl _)
          · exact Or.inr (Reachable.refl _)
        · simp only [P, hp, hq, ↓reduceDIte]
      rintro ⟨x, hx⟩
      have h := (propagate_on hc P hP a1 x).mp (by simp [P, ha1])
      dsimp only [P] at h
      have hx' : x ∈ A := hx
      rw [dif_pos hx'] at h
      exact h
    have ht2 : ∀ y, H2.Reachable ⟨b1, hb1⟩ y ∨ H2.Reachable ⟨b2, hb2⟩ y := by
      let P : Fin n → Prop := fun z =>
        if hz : z ∈ A then True
        else H2.Reachable ⟨b1, hb1⟩ ⟨z, mem_compl.mpr hz⟩ ∨
             H2.Reachable ⟨b2, hb2⟩ ⟨z, mem_compl.mpr hz⟩
      have hP : ∀ p q, H.Adj p q → (P p ↔ P q) := by
        intro p q hpq
        by_cases hp : p ∈ A <;> by_cases hq : q ∈ A
        · simp only [P, hp, hq, ↓reduceDIte]
        · simp only [P, hp, hq, ↓reduceDIte, true_iff]
          rcases hmem_pair hp (mem_compl.mpr hq) hpq with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact Or.inl (Reachable.refl _)
          · exact Or.inr (Reachable.refl _)
        · simp only [P, hp, hq, ↓reduceDIte, iff_true]
          rcases hmem_pair hq (mem_compl.mpr hp) hpq.symm with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact Or.inl (Reachable.refl _)
          · exact Or.inr (Reachable.refl _)
        · simp only [P, hp, hq, ↓reduceDIte]
          have h2 := (glueCut_adj_BB A H1 H2 F
            ⟨p, mem_compl.mpr hp⟩ ⟨q, mem_compl.mpr hq⟩).mp hpq
          exact or_congr ⟨fun h => h.trans h2.reachable, fun h => h.trans h2.symm.reachable⟩
            ⟨fun h => h.trans h2.reachable, fun h => h.trans h2.symm.reachable⟩
      rintro ⟨y, hy⟩
      have h := (propagate_on hc P hP b1 y).mp (by simp [P, mem_compl.mp hb1])
      dsimp only [P] at h
      rw [dif_neg (mem_compl.mp hy)] at h
      exact h
    refine ⟨ht1, ht2, ?_⟩
    by_contra hno
    push Not at hno
    obtain ⟨hn1, hn2⟩ := hno
    let P : Fin n → Prop := fun z =>
      if hz : z ∈ A then H1.Reachable ⟨a1, ha1⟩ ⟨z, hz⟩
      else H2.Reachable ⟨b1, hb1⟩ ⟨z, mem_compl.mpr hz⟩
    have hP : ∀ p q, H.Adj p q → (P p ↔ P q) := by
      intro p q hpq
      by_cases hp : p ∈ A <;> by_cases hq : q ∈ A
      · simp only [P, hp, hq, ↓reduceDIte]
        have h1 := (glueCut_adj_AA A H1 H2 F ⟨p, hp⟩ ⟨q, hq⟩).mp hpq
        exact ⟨fun h => h.trans h1.reachable, fun h => h.trans h1.symm.reachable⟩
      · simp only [P, hp, hq, ↓reduceDIte]
        rcases hmem_pair hp (mem_compl.mpr hq) hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact iff_of_true (Reachable.refl _) (Reachable.refl _)
        · exact iff_of_false hn1 hn2
      · simp only [P, hp, hq, ↓reduceDIte]
        rcases hmem_pair hq (mem_compl.mpr hp) hpq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact iff_of_true (Reachable.refl _) (Reachable.refl _)
        · exact iff_of_false hn2 hn1
      · simp only [P, hp, hq, ↓reduceDIte]
        have h2 := (glueCut_adj_BB A H1 H2 F
          ⟨p, mem_compl.mpr hp⟩ ⟨q, mem_compl.mpr hq⟩).mp hpq
        exact ⟨fun h => h.trans h2.reachable, fun h => h.trans h2.symm.reachable⟩
    have h := (propagate_on hc P hP a1 a2).mp (by simp [P, ha1])
    dsimp only [P] at h
    rw [dif_pos ha2] at h
    exact hn1 h
  · rintro ⟨ht1, ht2, hlink⟩
    rw [connected_iff_exists_forall_reachable]
    refine ⟨a1, fun z => ?_⟩
    have he1 : H.Adj a1 b1 := (glueCut_adj_AB A H1 H2 F ha1 hb1).mpr (Or.inl rfl)
    have he2 : H.Adj a2 b2 := (glueCut_adj_AB A H1 H2 F ha2 hb2).mpr (Or.inr rfl)
    let φ : H1 →g H := ⟨Subtype.val, fun {_ _} h => (glueCut_adj_AA A H1 H2 F _ _).mpr h⟩
    let ψ : H2 →g H := ⟨Subtype.val, fun {_ _} h => (glueCut_adj_BB A H1 H2 F _ _).mpr h⟩
    have h12 : H.Reachable a1 a2 := by
      rcases hlink with h | h
      · exact h.map φ
      · exact he1.reachable.trans ((h.map ψ).trans he2.symm.reachable)
    by_cases hz : z ∈ A
    · rcases ht1 ⟨z, hz⟩ with h | h
      · exact h.map φ
      · exact h12.trans (h.map φ)
    · rcases ht2 ⟨z, mem_compl.mpr hz⟩ with h | h
      · exact he1.reachable.trans (h.map ψ)
      · exact h12.trans (he2.reachable.trans (h.map ψ))

private lemma two_edge_cut_counts {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (a1 a2 b1 b2 : Fin n) (ha1 : a1 ∈ A) (ha2 : a2 ∈ A) (hb1 : b1 ∈ Aᶜ) (hb2 : b2 ∈ Aᶜ)
    (hne : s(a1, b1) ≠ s(a2, b2))
    (hcut : cutEdges G A = {s(a1, b1), s(a2, b2)}) :
    connectingCount G =
      3 * connCount (G.induce (A : Set (Fin n))) *
          connCount (G.induce ((Aᶜ : Finset (Fin n)) : Set (Fin n))) +
      connCount (G.induce (A : Set (Fin n))) *
          (splitOn (G.induce ((Aᶜ : Finset (Fin n)) : Set (Fin n))) ⟨b1, hb1⟩ ⟨b2, hb2⟩).ncard +
      (splitOn (G.induce (A : Set (Fin n))) ⟨a1, ha1⟩ ⟨a2, ha2⟩).ncard *
          connCount (G.induce ((Aᶜ : Finset (Fin n)) : Set (Fin n))) := by
  let G1 := G.induce (A : Set (Fin n))
  let G2 := G.induce ((Aᶜ : Finset (Fin n)) : Set (Fin n))
  let e1 : Sym2 (Fin n) := s(a1, b1)
  let e2 : Sym2 (Fin n) := s(a2, b2)
  let C1 := {H1 : SimpleGraph (A : Set (Fin n)) | H1 ≤ G1 ∧ H1.Connected}
  let C2 := {H2 : SimpleGraph ((Aᶜ : Finset (Fin n)) : Set (Fin n)) | H2 ≤ G2 ∧ H2.Connected}
  let S1 := splitOn G1 ⟨a1, ha1⟩ ⟨a2, ha2⟩
  let S2 := splitOn G2 ⟨b1, hb1⟩ ⟨b2, hb2⟩
  let T (F0 : Set (Sym2 (Fin n))) :=
    {t : SimpleGraph (A : Set (Fin n)) ×
         SimpleGraph ((Aᶜ : Finset (Fin n)) : Set (Fin n)) × Set (Sym2 (Fin n)) |
      t.1 ≤ G1 ∧ t.2.1 ≤ G2 ∧ t.2.2 = F0 ∧ (glueCut A t.1 t.2.1 F0).Connected}
  have hsub_cases : ∀ F : Set (Sym2 (Fin n)), F ⊆ {e1, e2} →
      F = ∅ ∨ F = {e1} ∨ F = {e2} ∨ F = {e1, e2} := by
    intro F hF
    by_cases h1 : e1 ∈ F <;> by_cases h2 : e2 ∈ F
    · right; right; right
      exact Set.Subset.antisymm hF (fun e he => by rcases he with rfl | rfl <;> assumption)
    · right; left
      ext e; simp only [Set.mem_singleton_iff]
      exact ⟨fun he => by
        rcases hF he with h | h
        · exact h
        · exact (h2 (h ▸ he)).elim,
        fun he => he ▸ h1⟩
    · right; right; left
      ext e; simp only [Set.mem_singleton_iff]
      exact ⟨fun he => by
        rcases hF he with h | h
        · exact (h1 (h ▸ he)).elim
        · exact h,
        fun he => he ▸ h2⟩
    · left
      ext e; simp only [Set.mem_empty_iff_false, iff_false]
      intro he; rcases hF he with rfl | rfl
      · exact h1 he
      · exact h2 he
  let All :=
    {t : SimpleGraph (A : Set (Fin n)) ×
         SimpleGraph ((Aᶜ : Finset (Fin n)) : Set (Fin n)) × Set (Sym2 (Fin n)) |
      t.1 ≤ G1 ∧ t.2.1 ≤ G2 ∧ t.2.2 ⊆ cutEdges G A ∧ (glueCut A t.1 t.2.1 t.2.2).Connected}
  have hunion : All = (T ∅ ∪ T {e1}) ∪ (T {e2} ∪ T {e1, e2}) := by
    ext ⟨H1, H2, F⟩
    simp only [All, T, Set.mem_union, Set.mem_ofPred_eq, hcut]
    constructor
    · rintro ⟨h1, h2, hF, hc⟩
      rcases hsub_cases F hF with rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl ⟨h1, h2, rfl, hc⟩)
      · exact Or.inl (Or.inr ⟨h1, h2, rfl, hc⟩)
      · exact Or.inr (Or.inl ⟨h1, h2, rfl, hc⟩)
      · exact Or.inr (Or.inr ⟨h1, h2, rfl, hc⟩)
    · rintro ((⟨h1, h2, rfl, hc⟩ | ⟨h1, h2, rfl, hc⟩) | (⟨h1, h2, rfl, hc⟩ | ⟨h1, h2, rfl, hc⟩))
      · exact ⟨h1, h2, Set.empty_subset _, hc⟩
      · exact ⟨h1, h2, Set.singleton_subset_iff.mpr (Or.inl rfl), hc⟩
      · exact ⟨h1, h2, Set.singleton_subset_iff.mpr (Or.inr rfl), hc⟩
      · exact ⟨h1, h2, Set.Subset.rfl, hc⟩
  have hdisj_T : ∀ F1 F2, F1 ≠ F2 → Disjoint (T F1) (T F2) := fun _ _ hne' =>
    Set.disjoint_left.mpr fun _ h1 h2 => hne' (h1.2.2.1.symm.trans h2.2.2.1)
  have hT_empty : T ∅ = ∅ := by
    ext ⟨H1, H2, F⟩; simp only [T, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, _, rfl, hc⟩
    have hprop := propagate_on hc (fun z => z ∈ A) (by
      intro x y hxy
      by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
      · simp [hx, hy]
      · exact ((glueCut_adj_AB A H1 H2 ∅ hx (mem_compl.mpr hy)).mp hxy).elim
      · exact ((glueCut_adj_AB A H1 H2 ∅ hy (mem_compl.mpr hx)).mp hxy.symm).elim
      · simp [hx, hy]) a1 b1
    exact (mem_compl.mp hb1) (hprop.mp ha1)
  have hT_single : ∀ (a b : Fin n) (ha : a ∈ A) (hb : b ∈ Aᶜ),
      (T {s(a, b)}).ncard = C1.ncard * C2.ncard := by
    intro a b ha hb
    have heq : T {s(a, b)} = C1 ×ˢ (C2 ×ˢ {({s(a, b)} : Set (Sym2 (Fin n)))}) := by
      ext ⟨H1, H2, F⟩
      simp only [T, C1, C2, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2, rfl, hc⟩
        obtain ⟨_, hc1, hc2⟩ :=
          (glueCut_one_connected_iff A H1 H2 a b ha hb {s(a, b)} Set.Subset.rfl).mp hc
        exact ⟨⟨h1, hc1⟩, ⟨h2, hc2⟩, rfl⟩
      · rintro ⟨⟨h1, hc1⟩, ⟨h2, hc2⟩, rfl⟩
        exact ⟨h1, h2, rfl,
          (glueCut_one_connected_iff A H1 H2 a b ha hb {s(a, b)} Set.Subset.rfl).mpr
            ⟨rfl, hc1, hc2⟩⟩
    rw [heq, Set.ncard_prod, Set.ncard_prod, Set.ncard_singleton, mul_one]
  have hT_pair : (T {e1, e2}).ncard =
      C1.ncard * C2.ncard + C1.ncard * S2.ncard + S1.ncard * C2.ncard := by
    let P12 := C1 ×ˢ C2
    let P1S := C1 ×ˢ S2
    let PS2 := S1 ×ˢ C2
    have hcard_eq : (T {e1, e2}).ncard = ((P12 ∪ P1S) ∪ PS2).ncard := by
      refine Set.ncard_congr (fun t _ => (t.1, t.2.1)) ?_ ?_ ?_
      · rintro ⟨H1, H2, F⟩ ⟨h1, h2, rfl, hc⟩
        obtain ⟨ht1, ht2, hlink⟩ :=
          (glueCut_pair_connected_iff A H1 H2 a1 a2 b1 b2 ha1 ha2 hb1 hb2).mp hc
        have h1c_of : H1.Reachable ⟨a1, ha1⟩ ⟨a2, ha2⟩ → H1.Connected := fun hr =>
          (connected_iff_exists_forall_reachable H1).mpr
            ⟨⟨a1, ha1⟩, fun x => (ht1 x).elim id (fun h => hr.trans h)⟩
        have h2c_of : H2.Reachable ⟨b1, hb1⟩ ⟨b2, hb2⟩ → H2.Connected := fun hr =>
          (connected_iff_exists_forall_reachable H2).mpr
            ⟨⟨b1, hb1⟩, fun y => (ht2 y).elim id (fun h => hr.trans h)⟩
        by_cases r1 : H1.Reachable ⟨a1, ha1⟩ ⟨a2, ha2⟩ <;>
        by_cases r2 : H2.Reachable ⟨b1, hb1⟩ ⟨b2, hb2⟩
        · exact Or.inl (Or.inl ⟨⟨h1, h1c_of r1⟩, ⟨h2, h2c_of r2⟩⟩)
        · exact Or.inl (Or.inr ⟨⟨h1, h1c_of r1⟩, ⟨h2, ht2, r2⟩⟩)
        · exact Or.inr ⟨⟨h1, ht1, r1⟩, ⟨h2, h2c_of r2⟩⟩
        · exact hlink.elim (fun h => (r1 h).elim) (fun h => (r2 h).elim)
      · rintro ⟨H1, H2, F⟩ ⟨H1', H2', F'⟩ ⟨_, _, rfl, _⟩ ⟨_, _, rfl, _⟩ heq
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        rfl
      · rintro ⟨H1, H2⟩ hmem
        have hpair : H1 ≤ G1 ∧ H2 ≤ G2 ∧ (glueCut A H1 H2 {e1, e2}).Connected := by
          rcases hmem with (⟨⟨h1, hc1⟩, ⟨h2, hc2⟩⟩ | ⟨⟨h1, hc1⟩, ⟨h2, ht2, _⟩⟩) |
              ⟨⟨h1, ht1, _⟩, ⟨h2, hc2⟩⟩
          · exact ⟨h1, h2, (glueCut_pair_connected_iff A H1 H2 a1 a2 b1 b2 ha1 ha2 hb1 hb2).mpr
              ⟨fun x => Or.inl (hc1 ⟨a1, ha1⟩ x), fun y => Or.inl (hc2 ⟨b1, hb1⟩ y),
               Or.inl (hc1 ⟨a1, ha1⟩ ⟨a2, ha2⟩)⟩⟩
          · exact ⟨h1, h2, (glueCut_pair_connected_iff A H1 H2 a1 a2 b1 b2 ha1 ha2 hb1 hb2).mpr
              ⟨fun x => Or.inl (hc1 ⟨a1, ha1⟩ x), ht2, Or.inl (hc1 ⟨a1, ha1⟩ ⟨a2, ha2⟩)⟩⟩
          · exact ⟨h1, h2, (glueCut_pair_connected_iff A H1 H2 a1 a2 b1 b2 ha1 ha2 hb1 hb2).mpr
              ⟨ht1, fun y => Or.inl (hc2 ⟨b1, hb1⟩ y), Or.inr (hc2 ⟨b1, hb1⟩ ⟨b2, hb2⟩)⟩⟩
        exact ⟨(H1, H2, {e1, e2}), ⟨hpair.1, hpair.2.1, rfl, hpair.2.2⟩, rfl⟩
    have hd1 : Disjoint P12 P1S :=
      Set.disjoint_left.mpr fun _ h1 h2 => h2.2.2.2 (h1.2.2 ⟨b1, hb1⟩ ⟨b2, hb2⟩)
    have hd2 : Disjoint (P12 ∪ P1S) PS2 :=
      Set.disjoint_left.mpr fun _ h1 h2 => by
        rcases h1 with h1 | h1
        · exact h2.1.2.2 (h1.1.2 ⟨a1, ha1⟩ ⟨a2, ha2⟩)
        · exact h2.1.2.2 (h1.1.2 ⟨a1, ha1⟩ ⟨a2, ha2⟩)
    rw [hcard_eq, Set.ncard_union_eq hd2 (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq hd1 (Set.toFinite _) (Set.toFinite _),
      Set.ncard_prod, Set.ncard_prod, Set.ncard_prod]
  have hne_0_1 : (∅ : Set (Sym2 (Fin n))) ≠ {e1} := Set.empty_ne_singleton e1
  have hne_0_2 : (∅ : Set (Sym2 (Fin n))) ≠ {e2} := Set.empty_ne_singleton e2
  have hne_0_12 : (∅ : Set (Sym2 (Fin n))) ≠ {e1, e2} :=
    fun h => (Set.mem_empty_iff_false e1).mp (h.symm ▸ Or.inl rfl)
  have hne_1_2 : ({e1} : Set (Sym2 (Fin n))) ≠ {e2} :=
    fun h => hne (Set.singleton_injective h)
  have hne_1_12 : ({e1} : Set (Sym2 (Fin n))) ≠ {e1, e2} :=
    fun h => hne (Set.mem_singleton_iff.mp (h.symm ▸ Or.inr rfl)).symm
  have hne_2_12 : ({e2} : Set (Sym2 (Fin n))) ≠ {e1, e2} :=
    fun h => hne (Set.mem_singleton_iff.mp (h.symm ▸ Or.inl rfl))
  have hd_left : Disjoint (T ∅) (T {e1}) := hdisj_T _ _ hne_0_1
  have hd_right : Disjoint (T {e2}) (T {e1, e2}) := hdisj_T _ _ hne_2_12
  have hd_mid : Disjoint (T ∅ ∪ T {e1}) (T {e2} ∪ T {e1, e2}) :=
    Disjoint.union_left
      (Disjoint.union_right (hdisj_T _ _ hne_0_2) (hdisj_T _ _ hne_0_12))
      (Disjoint.union_right (hdisj_T _ _ hne_1_2) (hdisj_T _ _ hne_1_12))
  unfold connectingCount
  rw [count_across_cut G A (fun H => H.Connected)]
  change All.ncard = _
  rw [hunion, Set.ncard_union_eq hd_mid (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq hd_left (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq hd_right (Set.toFinite _) (Set.toFinite _),
    hT_empty, Set.ncard_empty, zero_add,
    hT_single a1 b1 ha1 hb1, hT_single a2 b2 ha2 hb2, hT_pair]
  change C1.ncard * C2.ncard + (C1.ncard * C2.ncard +
    (C1.ncard * C2.ncard + C1.ncard * S2.ncard + S1.ncard * C2.ncard)) =
    3 * C1.ncard * C2.ncard + C1.ncard * S2.ncard + S1.ncard * C2.ncard
  ring

private lemma cut_pair_endpoints {n : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)}
    (hcut : (cutEdges G A).ncard = 2) :
    ∃ a1 a2 b1 b2 : Fin n, a1 ∈ A ∧ a2 ∈ A ∧ b1 ∈ Aᶜ ∧ b2 ∈ Aᶜ ∧
      s(a1, b1) ≠ s(a2, b2) ∧ cutEdges G A = {s(a1, b1), s(a2, b2)} := by
  obtain ⟨e1, e2, hne, hset⟩ := Set.ncard_eq_two.mp hcut
  have he1 : e1 ∈ cutEdges G A := hset.symm ▸ Or.inl rfl
  have he2 : e2 ∈ cutEdges G A := hset.symm ▸ Or.inr rfl
  have hex : ∀ e ∈ cutEdges G A, ∃ a b, a ∈ A ∧ b ∈ Aᶜ ∧ e = s(a, b) := by
    intro e ⟨_, ⟨a, ha, hae⟩, ⟨b, hb, hbe⟩⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      rcases Sym2.mem_iff.mp hae with rfl | rfl <;>
      rcases Sym2.mem_iff.mp hbe with rfl | rfl
      · exact ((mem_compl.mp hb) ha).elim
      · exact ⟨a, b, ha, hb, rfl⟩
      · exact ⟨a, b, ha, hb, Sym2.eq_swap⟩
      · exact ((mem_compl.mp hb) ha).elim
  obtain ⟨a1, b1, ha1, hb1, rfl⟩ := hex e1 he1
  obtain ⟨a2, b2, ha2, hb2, rfl⟩ := hex e2 he2
  exact ⟨a1, a2, b1, b2, ha1, ha2, hb1, hb2, hne, hset⟩

/-- Every 2-edge-cut of a half-connected graph with both sides of size `≥ 2`
induces subgraphs strictly above reliability `1/2` on both sides, and both
sides have size `≥ 4`. -/
theorem half_two_edge_cut_bounds {n : ℕ} {G : SimpleGraph (Fin n)}
    (hhalf : IsHalfConnected G) (A : Finset (Fin n))
    (hA2 : 2 ≤ A.card) (hB2 : 2 ≤ Aᶜ.card)
    (hcut : (cutEdges G A).ncard = 2) :
    2 ^ (G.induce (A : Set (Fin n))).edgeSet.ncard < 2 * connCount (G.induce (A : Set (Fin n))) ∧
    2 ^ (G.induce ((Aᶜ : Finset (Fin n)) : Set (Fin n))).edgeSet.ncard <
      2 * connCount (G.induce ((Aᶜ : Finset (Fin n)) : Set (Fin n))) ∧
    4 ≤ A.card ∧ 4 ≤ Aᶜ.card := by
  obtain ⟨a1, a2, b1, b2, ha1, ha2, hb1, hb2, hne, hset⟩ := cut_pair_endpoints hcut
  let G1 := G.induce (A : Set (Fin n))
  let G2 := G.induce ((Aᶜ : Finset (Fin n)) : Set (Fin n))
  have hcc := two_edge_cut_counts G A a1 a2 b1 b2 ha1 ha2 hb1 hb2 hne hset
  have hedge : G.edgeSet.ncard = G1.edgeSet.ncard + G2.edgeSet.ncard + 2 := by
    rw [bipartition_edge_card G A, hcut]
  have heq : 3 * connCount G1 * connCount G2 +
      connCount G1 * (splitOn G2 ⟨b1, hb1⟩ ⟨b2, hb2⟩).ncard +
      (splitOn G1 ⟨a1, ha1⟩ ⟨a2, ha2⟩).ncard * connCount G2 =
      2 * (2 ^ G1.edgeSet.ncard * 2 ^ G2.edgeSet.ncard) := by
    unfold IsHalfConnected at hhalf
    rw [hcc, hedge, pow_add, pow_add] at hhalf
    change 2 * (3 * connCount G1 * connCount G2 +
      connCount G1 * (splitOn G2 ⟨b1, hb1⟩ ⟨b2, hb2⟩).ncard +
      (splitOn G1 ⟨a1, ha1⟩ ⟨a2, ha2⟩).ncard * connCount G2) =
      2 ^ G1.edgeSet.ncard * 2 ^ G2.edgeSet.ncard * 4 at hhalf
    omega
  have hs1 := conn_add_split_le_all G1 ⟨a1, ha1⟩ ⟨a2, ha2⟩
  have hs2 := conn_add_split_le_all G2 ⟨b1, hb1⟩ ⟨b2, hb2⟩
  have hlt1 := connCount_lt_all G1 (by rw [card_finset_set]; exact hA2)
  have hlt2 := connCount_lt_all G2 (by rw [card_finset_set]; exact hB2)
  have hineq : 2 * (2 ^ G1.edgeSet.ncard * 2 ^ G2.edgeSet.ncard) ≤
      connCount G1 * 2 ^ G2.edgeSet.ncard +
      connCount G2 * 2 ^ G1.edgeSet.ncard +
      connCount G1 * connCount G2 := by
    nlinarith
  have hgt1 : 2 ^ G1.edgeSet.ncard < 2 * connCount G1 := by
    by_contra hle; push Not at hle
    nlinarith
  have hgt2 : 2 ^ G2.edgeSet.ncard < 2 * connCount G2 := by
    by_contra hle; push Not at hle
    nlinarith
  have hA4 : 4 ≤ A.card := by
    by_contra hlt; push Not at hlt
    have := two_mul_connCount_le_of_card_le_three G1
      (by rw [card_finset_set]; exact hA2) (by rw [card_finset_set]; omega)
    omega
  have hB4 : 4 ≤ Aᶜ.card := by
    by_contra hlt; push Not at hlt
    have := two_mul_connCount_le_of_card_le_three G2
      (by rw [card_finset_set]; exact hB2) (by rw [card_finset_set]; omega)
    omega
  exact ⟨hgt1, hgt2, hA4, hB4⟩

/-! ### Part 4: No adjacent degree-2 vertices and sharp small-degree bounds -/

/-- In any half-connected graph on `n ≥ 4` vertices, no two adjacent vertices
both have degree `2`. -/
theorem half_no_adj_deg2 {n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 4 ≤ n) (hhalf : IsHalfConnected G) {u v : Fin n}
    (huv : G.Adj u v) (hdu : G.degree u = 2) (hdv : G.degree v = 2) : False := by
  have hnb_u : ∃ x, x ≠ v ∧ G.neighborFinset u = {v, x} := by
    have hc : ((G.neighborFinset u).erase v).card = 1 := by
      rw [card_erase_of_mem ((mem_neighborFinset _ _ _).mpr huv),
        card_neighborFinset_eq_degree, hdu]
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
    have hxv : x ≠ v := (mem_erase.mp (hx.symm ▸ mem_singleton_self x)).1
    refine ⟨x, hxv, ?_⟩
    ext z
    by_cases hzv : z = v
    · subst hzv; simp [(mem_neighborFinset _ _ _).mpr huv]
    · simp only [mem_insert, mem_singleton, hzv, false_or]
      have := Finset.ext_iff.mp hx z
      simpa only [mem_erase, mem_singleton, hzv, ne_eq, not_false_eq_true, true_and] using this
  have hnb_v : ∃ y, y ≠ u ∧ G.neighborFinset v = {u, y} := by
    have hc : ((G.neighborFinset v).erase u).card = 1 := by
      rw [card_erase_of_mem ((mem_neighborFinset _ _ _).mpr huv.symm),
        card_neighborFinset_eq_degree, hdv]
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hc
    have hyu : y ≠ u := (mem_erase.mp (hy.symm ▸ mem_singleton_self y)).1
    refine ⟨y, hyu, ?_⟩
    ext z
    by_cases hzu : z = u
    · subst hzu; simp [(mem_neighborFinset _ _ _).mpr huv.symm]
    · simp only [mem_insert, mem_singleton, hzu, false_or]
      have := Finset.ext_iff.mp hy z
      simpa only [mem_erase, mem_singleton, hzu, ne_eq, not_false_eq_true, true_and] using this
  obtain ⟨x, hxv, hxu_eq⟩ := hnb_u
  obtain ⟨y, hyu, hyv_eq⟩ := hnb_v
  have hux : G.Adj u x :=
    (mem_neighborFinset _ _ _).mp (hxu_eq.symm ▸ mem_insert_of_mem (mem_singleton_self x))
  have hvy : G.Adj v y :=
    (mem_neighborFinset _ _ _).mp (hyv_eq.symm ▸ mem_insert_of_mem (mem_singleton_self y))
  have hxu : x ≠ u := hux.ne.symm
  have hyv : y ≠ v := hvy.ne.symm
  by_cases hxy : x = y
  · subst hxy
    have hconn := half_no_cut_vertex (by omega : 3 ≤ n) hhalf x
    have hrest : ∃ z : Fin n, z ≠ u ∧ z ≠ v ∧ z ≠ x := by
      have hcard : ({u, v, x} : Finset (Fin n)).card ≤ 3 := by
        calc
          ({u, v, x} : Finset (Fin n)).card ≤ ({v, x} : Finset (Fin n)).card + 1 := card_insert_le _ _
          _ ≤ 1 + 1 + 1 := by
            have := card_insert_le v ({x} : Finset (Fin n))
            rw [card_singleton] at this; omega
          _ = 3 := rfl
      have hlt : ({u, v, x} : Finset (Fin n)).card < (univ : Finset (Fin n)).card := by
        rw [card_univ, Fintype.card_fin]; omega
      have hne : (univ \ ({u, v, x} : Finset (Fin n))).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro he
        exact not_lt_of_ge (card_le_card (sdiff_eq_empty_iff_subset.mp he)) hlt
      obtain ⟨z, hz⟩ := hne
      have hz' := (mem_sdiff.mp hz).2
      simp only [mem_insert, mem_singleton, not_or] at hz'
      exact ⟨z, hz'.1, hz'.2.1, hz'.2.2⟩
    obtain ⟨z, hzu, hzv, hzx⟩ := hrest
    have hprop := propagate_on hconn (fun p => p.val = u ∨ p.val = v) (by
      intro p q hpq
      have hGpq : G.Adj p.val q.val := hpq
      constructor
      · rintro (hp | hp)
        · have hmem : q.val ∈ G.neighborFinset u := (mem_neighborFinset _ _ _).mpr (hp ▸ hGpq)
          rw [hxu_eq, mem_insert, mem_singleton] at hmem
          exact Or.inr (hmem.resolve_right q.property)
        · have hmem : q.val ∈ G.neighborFinset v := (mem_neighborFinset _ _ _).mpr (hp ▸ hGpq)
          rw [hyv_eq, mem_insert, mem_singleton] at hmem
          exact Or.inl (hmem.resolve_right q.property)
      · rintro (hq | hq)
        · have hmem : p.val ∈ G.neighborFinset u := (mem_neighborFinset _ _ _).mpr (hq ▸ hGpq.symm)
          rw [hxu_eq, mem_insert, mem_singleton] at hmem
          exact Or.inr (hmem.resolve_right p.property)
        · have hmem : p.val ∈ G.neighborFinset v := (mem_neighborFinset _ _ _).mpr (hq ▸ hGpq.symm)
          rw [hyv_eq, mem_insert, mem_singleton] at hmem
          exact Or.inl (hmem.resolve_right p.property)) ⟨u, hxu.symm⟩ ⟨z, hzx⟩
    rcases hprop.mp (Or.inl rfl) with h | h
    · exact hzu h
    · exact hzv h
  · let A : Finset (Fin n) := {u, v}
    have hA_card : A.card = 2 := card_pair huv.ne
    have hB_card : 2 ≤ Aᶜ.card := by
      have hsum : A.card + Aᶜ.card = n := by
        simpa only [Fintype.card_fin] using Finset.card_add_card_compl A
      omega
    have hcut_eq : cutEdges G A = {s(u, x), s(v, y)} := by
      ext e
      induction e using Sym2.inductionOn with
      | _ p q =>
        simp only [cutEdges, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hpq, ⟨a, ha, hae⟩, ⟨b, hb, hbe⟩⟩
          have hadj : G.Adj p q := (mem_edgeSet _).mp hpq
          have hab : (p = a ∧ q = b) ∨ (p = b ∧ q = a) := by
            rcases Sym2.mem_iff.mp hae with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hbe with rfl | rfl
            · exact ((mem_compl.mp hb) ha).elim
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact ((mem_compl.mp hb) ha).elim
          have hside : ∀ a b, a ∈ A → b ∈ Aᶜ → G.Adj a b →
              s(a, b) = s(u, x) ∨ s(a, b) = s(v, y) := by
            intro a b ha' hb' hadj'
            simp only [A, mem_insert, mem_singleton] at ha'
            simp only [mem_compl, A, mem_insert, mem_singleton, not_or] at hb'
            rcases ha' with rfl | rfl
            · have hm : b ∈ G.neighborFinset a := (mem_neighborFinset _ _ _).mpr hadj'
              rw [hxu_eq, mem_insert, mem_singleton] at hm
              exact Or.inl (by rw [hm.resolve_left hb'.2])
            · have hm : b ∈ G.neighborFinset a := (mem_neighborFinset _ _ _).mpr hadj'
              rw [hyv_eq, mem_insert, mem_singleton] at hm
              exact Or.inr (by rw [hm.resolve_left hb'.1])
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hside p q ha hb hadj
          · rw [Sym2.eq_swap]; exact hside q p ha hb hadj.symm
        · rintro (heq | heq)
          · rw [heq]
            refine ⟨(mem_edgeSet _).mpr hux, ⟨u, mem_insert_self _ _, Sym2.mem_mk_left _ _⟩,
              ⟨x, ?_, Sym2.mem_mk_right _ _⟩⟩
            simp only [mem_compl, A, mem_insert, mem_singleton, not_or]; exact ⟨hxu, hxv⟩
          · rw [heq]
            refine ⟨(mem_edgeSet _).mpr hvy,
              ⟨v, mem_insert_of_mem (mem_singleton_self _), Sym2.mem_mk_left _ _⟩,
              ⟨y, ?_, Sym2.mem_mk_right _ _⟩⟩
            simp only [mem_compl, A, mem_insert, mem_singleton, not_or]; exact ⟨hyu, hyv⟩
    have hne_e : s(u, x) ≠ s(v, y) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
      · exact huv.ne h
      · exact hyu h.symm
    have hcut_card : (cutEdges G A).ncard = 2 := by
      rw [hcut_eq, Set.ncard_pair hne_e]
    have h4 := (half_two_edge_cut_bounds hhalf A (by omega) hB_card hcut_card).2.2.1
    omega

/-- In any half-connected graph, every independent set `I` of vertices of degree `≤ d`
satisfies `(2 ^ d) ^ |I| ≤ 2 * (2 ^ d - 1) ^ |I|`. -/
theorem half_indep_small_deg_card_le {n d : ℕ} {G : SimpleGraph (Fin n)}
    (hhalf : IsHalfConnected G) (I : Finset (Fin n))
    (hind : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)
    (hdeg : ∀ v ∈ I, G.degree v ≤ d) :
    (2 ^ d) ^ I.card ≤ 2 * (2 ^ d - 1) ^ I.card := by
  have hn := half_connected_two_le_order hhalf
  have hbound := indep_isolated_bound G hn I hind hdeg
  have hmul : 2 ^ G.edgeSet.ncard * (2 ^ d) ^ I.card ≤
      2 ^ G.edgeSet.ncard * (2 * (2 ^ d - 1) ^ I.card) := by
    calc
      2 ^ G.edgeSet.ncard * (2 ^ d) ^ I.card
          = 2 * connectingCount G * (2 ^ d) ^ I.card := by rw [← hhalf]
      _ = 2 * (connectingCount G * (2 ^ d) ^ I.card) := by ring
      _ ≤ 2 * (2 ^ G.edgeSet.ncard * (2 ^ d - 1) ^ I.card) := Nat.mul_le_mul_left 2 hbound
      _ = 2 ^ G.edgeSet.ncard * (2 * (2 ^ d - 1) ^ I.card) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (Nat.two_pow_pos _)

private lemma card_le_of_ratio_fail {m k M : ℕ} (hm : 1 ≤ m)
    (hle : m ^ k ≤ 2 * (m - 1) ^ k)
    (hfail : 2 * (m - 1) ^ (M + 1) < m ^ (M + 1)) : k ≤ M := by
  by_contra hgt
  have hge : M + 1 ≤ k := by omega
  have h1 : (m - 1) ^ k = (m - 1) ^ (M + 1) * (m - 1) ^ (k - (M + 1)) := by
    rw [← pow_add, Nat.add_sub_cancel' hge]
  have h2 : m ^ k = m ^ (M + 1) * m ^ (k - (M + 1)) := by
    rw [← pow_add, Nat.add_sub_cancel' hge]
  have hstrict : 2 * (m - 1) ^ k < m ^ k := by
    rw [h1, h2]
    calc
      2 * ((m - 1) ^ (M + 1) * (m - 1) ^ (k - (M + 1)))
          = (2 * (m - 1) ^ (M + 1)) * (m - 1) ^ (k - (M + 1)) := by ring
      _ < m ^ (M + 1) * m ^ (k - (M + 1)) := by
        by_cases hz : (m - 1) ^ (k - (M + 1)) = 0
        · rw [hz, mul_zero]; exact Nat.mul_pos (Nat.pow_pos hm) (Nat.pow_pos hm)
        · exact lt_of_lt_of_le
            (Nat.mul_lt_mul_of_pos_right hfail (Nat.pos_of_ne_zero hz))
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _))
  omega

/-- An independent set of degree `≤ 2` vertices in a half-connected graph has size `≤ 2`. -/
theorem half_indep_deg2_card_le {n : ℕ} {G : SimpleGraph (Fin n)}
    (hhalf : IsHalfConnected G) (I : Finset (Fin n))
    (hind : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) (hdeg : ∀ v ∈ I, G.degree v ≤ 2) :
    I.card ≤ 2 :=
  card_le_of_ratio_fail (by decide : 1 ≤ 2 ^ 2)
    (half_indep_small_deg_card_le hhalf I hind hdeg) (by decide)

/-- An independent set of degree `≤ 3` vertices in a half-connected graph has size `≤ 5`. -/
theorem half_indep_deg3_card_le {n : ℕ} {G : SimpleGraph (Fin n)}
    (hhalf : IsHalfConnected G) (I : Finset (Fin n))
    (hind : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) (hdeg : ∀ v ∈ I, G.degree v ≤ 3) :
    I.card ≤ 5 :=
  card_le_of_ratio_fail (by decide : 1 ≤ 2 ^ 3)
    (half_indep_small_deg_card_le hhalf I hind hdeg) (by decide)

/-- An independent set of degree `≤ 4` vertices in a half-connected graph has size `≤ 10`. -/
theorem half_indep_deg4_card_le {n : ℕ} {G : SimpleGraph (Fin n)}
    (hhalf : IsHalfConnected G) (I : Finset (Fin n))
    (hind : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) (hdeg : ∀ v ∈ I, G.degree v ≤ 4) :
    I.card ≤ 10 :=
  card_le_of_ratio_fail (by decide : 1 ≤ 2 ^ 4)
    (half_indep_small_deg_card_le hhalf I hind hdeg) (by decide)

/-- Every half-connected graph on `n ≥ 4` vertices has at most `2` vertices of degree `2`. -/
theorem half_at_most_two_deg2 {n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 4 ≤ n) (hhalf : IsHalfConnected G) :
    (univ.filter (fun v : Fin n => G.degree v = 2)).card ≤ 2 := by
  let I := univ.filter (fun v : Fin n => G.degree v = 2)
  exact half_indep_deg2_card_le hhalf I
    (fun u hu v hv huv => half_no_adj_deg2 hn hhalf huv (mem_filter.mp hu).2 (mem_filter.mp hv).2)
    (fun v hv => le_of_eq (mem_filter.mp hv).2)

/-! ### Part 5: Deleting a degree-2 vertex strictly raises reliability above `1/2` -/

/-- Deleting any vertex of degree `2` from a half-connected graph on `n ≥ 4` vertices
yields a graph strictly above reliability `1/2`. -/
theorem half_deg2_del_gt_half {n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 4 ≤ n) (hhalf : IsHalfConnected G) {v : Fin n} (hdv : G.degree v = 2) :
    2 ^ (G.induce ({v}ᶜ : Set (Fin n))).edgeSet.ncard <
      2 * connCount (G.induce ({v}ᶜ : Set (Fin n))) := by
  let A : Finset (Fin n) := {v}
  have hset_eq : ((Aᶜ : Finset (Fin n)) : Set (Fin n)) = ({v}ᶜ : Set (Fin n)) := by
    ext x; simp [A]
  rw [← edge_ncard_eq_of_eq_set hset_eq, ← connCount_eq_of_eq_set hset_eq]
  have hnb_card : (G.neighborFinset v).card = 2 := by rw [card_neighborFinset_eq_degree, hdv]
  obtain ⟨u, w, huw, hnb⟩ := Finset.card_eq_two.mp hnb_card
  have hvu : G.Adj v u := (mem_neighborFinset _ _ _).mp (hnb.symm ▸ mem_insert_self u {w})
  have hvw : G.Adj v w :=
    (mem_neighborFinset _ _ _).mp (hnb.symm ▸ mem_insert_of_mem (mem_singleton_self w))
  have hvA : v ∈ A := mem_singleton_self v
  have huB : u ∈ Aᶜ := by simp [A, hvu.ne.symm]
  have hwB : w ∈ Aᶜ := by simp [A, hvw.ne.symm]
  have hcut : cutEdges G A = {s(v, u), s(v, w)} := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [cutEdges, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hxy, ⟨a, ha, hae⟩, ⟨b, hb, hbe⟩⟩
        have hadj : G.Adj x y := (mem_edgeSet _).mp hxy
        have hav : a = v := mem_singleton.mp ha
        subst a
        have hbv : b ≠ v := by simpa [A] using hb
        rcases Sym2.mem_iff.mp hae with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hbe with rfl | rfl
        · exact (hbv rfl).elim
        · have hm : b ∈ G.neighborFinset v := (mem_neighborFinset _ _ _).mpr hadj
          rw [hnb, mem_insert, mem_singleton] at hm
          exact hm.imp (fun h => by rw [h]) (fun h => by rw [h])
        · have hm : b ∈ G.neighborFinset v := (mem_neighborFinset _ _ _).mpr hadj.symm
          rw [hnb, mem_insert, mem_singleton] at hm
          rw [Sym2.eq_swap]
          exact hm.imp (fun h => by rw [h]) (fun h => by rw [h])
        · exact (hbv rfl).elim
      · rintro (heq | heq)
        · rw [heq]; exact ⟨(mem_edgeSet _).mpr hvu, ⟨v, hvA, Sym2.mem_mk_left _ _⟩,
            ⟨u, huB, Sym2.mem_mk_right _ _⟩⟩
        · rw [heq]; exact ⟨(mem_edgeSet _).mpr hvw, ⟨v, hvA, Sym2.mem_mk_left _ _⟩,
            ⟨w, hwB, Sym2.mem_mk_right _ _⟩⟩
  have hne : s(v, u) ≠ s(v, w) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
    · exact huw h
    · exact hvw.ne h
  have hcc := two_edge_cut_counts G A v v u w hvA hvA huB hwB hne hcut
  let G1 := G.induce (A : Set (Fin n))
  let G2 := G.induce ((Aᶜ : Finset (Fin n)) : Set (Fin n))
  have hG1_sub : ∀ x y : (A : Set (Fin n)), x = y := fun x y =>
    Subtype.ext ((mem_singleton.mp x.property).trans (mem_singleton.mp y.property).symm)
  have hG1_edge : G1.edgeSet.ncard = 0 := by
    have he : G1.edgeSet = ∅ := by
      ext e; induction e using Sym2.inductionOn with
      | _ x y =>
        simp only [mem_edgeSet, Set.mem_empty_iff_false, iff_false]
        intro hxy; exact hxy.ne (hG1_sub x y)
    rw [he, Set.ncard_empty]
  have hG1_conn : connCount G1 = 1 := by
    unfold connCount
    have he : {H : SimpleGraph (A : Set (Fin n)) | H ≤ G1 ∧ H.Connected} = {G1} := by
      ext H; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro _; ext x y
        exact ⟨fun h => (h.ne (hG1_sub x y)).elim, fun h => (h.ne (hG1_sub x y)).elim⟩
      · rintro rfl
        exact ⟨le_rfl, (connected_iff_exists_forall_reachable G1).mpr
          ⟨⟨v, hvA⟩, fun y => by rw [hG1_sub y ⟨v, hvA⟩]⟩⟩
    rw [he, Set.ncard_singleton]
  have hG1_split : (splitOn G1 ⟨v, hvA⟩ ⟨v, hvA⟩).ncard = 0 := by
    have he : splitOn G1 ⟨v, hvA⟩ ⟨v, hvA⟩ = ∅ := by
      ext H; simp only [splitOn, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, _, hnr⟩; exact hnr (Reachable.refl _)
    rw [he, Set.ncard_empty]
  have hedge : G.edgeSet.ncard = G2.edgeSet.ncard + 2 := by
    rw [bipartition_edge_card G A, hG1_edge, zero_add, hcut, Set.ncard_pair hne]
  have hrel : 3 * connCount G2 + (splitOn G2 ⟨u, huB⟩ ⟨w, hwB⟩).ncard =
      2 * 2 ^ G2.edgeSet.ncard := by
    unfold IsHalfConnected at hhalf
    rw [hcc, hG1_conn, hG1_split, hedge, pow_add] at hhalf
    change 2 * (3 * 1 * connCount G2 + 1 * (splitOn G2 ⟨u, huB⟩ ⟨w, hwB⟩).ncard +
      0 * connCount G2) = 2 ^ G2.edgeSet.ncard * 4 at hhalf
    omega
  have hz_ex : ∃ z : Fin n, z ∈ Aᶜ ∧ z ≠ u ∧ z ≠ w := by
    have hcard : ({v, u, w} : Finset (Fin n)).card ≤ 3 := by
      calc
        ({v, u, w} : Finset (Fin n)).card ≤ ({u, w} : Finset (Fin n)).card + 1 := card_insert_le _ _
        _ = 3 := by rw [card_pair huw]
    have hlt : ({v, u, w} : Finset (Fin n)).card < (univ : Finset (Fin n)).card := by
      rw [card_univ, Fintype.card_fin]; omega
    have hne' : (univ \ ({v, u, w} : Finset (Fin n))).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he; exact not_lt_of_ge (card_le_card (sdiff_eq_empty_iff_subset.mp he)) hlt
    obtain ⟨z, hz⟩ := hne'
    have hz' := (mem_sdiff.mp hz).2
    simp only [mem_insert, mem_singleton, not_or] at hz'
    exact ⟨z, by simp [A, hz'.1], hz'.2.1, hz'.2.2⟩
  obtain ⟨z, hzB, hzu, hzw⟩ := hz_ex
  have hlt := conn_add_split_lt_all G2 ⟨u, huB⟩ ⟨w, hwB⟩ ⟨z, hzB⟩
    (fun h => hzu (congrArg Subtype.val h))
    (fun h => hzw (congrArg Subtype.val h))
  change 2 ^ G2.edgeSet.ncard < 2 * connCount G2
  omega

#print axioms half_no_cut_vertex
#print axioms half_no_bridge
#print axioms half_min_deg_ge_two
#print axioms half_two_edge_cut_bounds
#print axioms half_no_adj_deg2
#print axioms half_indep_small_deg_card_le
#print axioms half_indep_deg2_card_le
#print axioms half_indep_deg3_card_le
#print axioms half_indep_deg4_card_le
#print axioms half_at_most_two_deg2
#print axioms half_deg2_del_gt_half
end OMA.S_half_connected_spanning_subgraphs.Structure
