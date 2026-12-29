import Core
import Mathlib.Tactic.Linarith

/-! Explicit global order upper bounds for sparse colorable, bounded-degree,
and `d`-degenerate half-connected graphs.

Main results:
* `half_connected_two_le_order`: every half-connected graph has at least 2 vertices.
* `degenerate_edge_bound`: `IsDegenerate G d → |E(G)| ≤ d * n`.
* `degenerate_colorable`: `IsDegenerate G d →` proper `(d + 1)`-coloring of `G`.
* `indep_isolated_bound`: for `2 ≤ n`, an independent set `I` of vertices of degree `≤ k`
  satisfies `connectingCount G * (2 ^ k) ^ |I| ≤ 2 ^ |E(G)| * (2 ^ k - 1) ^ |I|`.
* `indep_card_lt_pow2`: in a half-connected graph, any independent set of vertices of
  degree `≤ k` has size `< 2 ^ k`.
* `sparse_colorable_order_bound`: if `|E(G)| ≤ c * n`, `G` has a proper `q`-coloring,
  and `IsHalfConnected G`, then `n < q * (2 * c + 1) * 2 ^ (2 * c)`.
* `degenerate_order_bound`: if `IsDegenerate G d` and `IsHalfConnected G`, then
  `n < (d + 1) * (2 * d + 1) * 2 ^ (2 * d)`.
* `max_degree_order_bound`: if `∀ v, G.degree v ≤ Δ` and `IsHalfConnected G`, then
  `n < (Δ + 1) * 2 ^ Δ`.
* Corollaries for 2-degenerate (`n < 240`), 5-degenerate (`n < 67584`), and
  5-degenerate graphs with `|E| ≤ 3n` (`n < 2688`, covering all planar graphs
  without invoking the Four Color Theorem). -/
namespace OMA.S_half_connected_spanning_subgraphs.Degenerate
open SimpleGraph Finset
open scoped Classical

/-- A graph is `d`-degenerate if every nonempty vertex subset contains a vertex
with at most `d` neighbors inside that subset. -/
def IsDegenerate {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → ∃ v ∈ S, (S.filter (G.Adj v)).card ≤ d

/-- Every half-connected graph has at least `2` vertices. -/
theorem half_connected_two_le_order {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : IsHalfConnected G) : 2 ≤ n := by
  by_contra hn
  have hcases : n = 0 ∨ n = 1 := by omega
  rcases hcases with rfl | rfl
  · have hcc : connectingCount G = 0 := by
      unfold connectingCount
      have he : {H : SimpleGraph (Fin 0) | H ≤ G ∧ H.Connected} = ∅ := by
        ext H; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, hc⟩
        exact IsEmpty.false hc.nonempty.some
      rw [he, Set.ncard_empty]
    have hed : G.edgeSet.ncard = 0 := by
      have he : G.edgeSet = ∅ := by
        ext e
        induction e using Sym2.inductionOn with
        | _ x _ => exact x.elim0
      rw [he, Set.ncard_empty]
    unfold IsHalfConnected at h
    rw [hcc, hed] at h
    omega
  · have hed : G.edgeSet.ncard = 0 := by
      have he : G.edgeSet = ∅ := by
        ext e
        induction e using Sym2.inductionOn with
        | _ x y =>
          simp only [mem_edgeSet, Set.mem_empty_iff_false, iff_false]
          intro hxy
          exact hxy.ne (Subsingleton.elim x y)
      rw [he, Set.ncard_empty]
    have hcc : connectingCount G = 1 := by
      unfold connectingCount
      have he : {H : SimpleGraph (Fin 1) | H ≤ G ∧ H.Connected} = {G} := by
        ext H
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hHG, _⟩
          ext x y
          exact ⟨fun h => (h.ne (Subsingleton.elim x y)).elim,
                 fun h => (h.ne (Subsingleton.elim x y)).elim⟩
        · rintro rfl
          exact ⟨le_rfl, (connected_iff_exists_forall_reachable H).mpr
            ⟨(0 : Fin 1), fun i => by rw [Subsingleton.elim i (0 : Fin 1)]⟩⟩
      rw [he, Set.ncard_singleton]
    unfold IsHalfConnected at h
    rw [hcc, hed] at h
    omega

private lemma degenerate_edge_bound_subset {n d : ℕ} {G : SimpleGraph (Fin n)}
    (hd : IsDegenerate G d) :
    ∀ S : Finset (Fin n), {e ∈ G.edgeSet | ∀ u ∈ e, u ∈ S}.ncard ≤ d * S.card := by
  intro S
  induction hm : S.card generalizing S with
  | zero =>
    have hS : S = ∅ := card_eq_zero.mp hm
    subst hS
    have he : {e ∈ G.edgeSet | ∀ u ∈ e, u ∈ (∅ : Finset (Fin n))} = ∅ := by
      ext e
      induction e using Sym2.inductionOn with
      | _ x _ =>
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro _ hall
        exact Finset.notMem_empty x (hall x (Sym2.mem_mk_left x _))
    rw [he, Set.ncard_empty, Nat.mul_zero]
  | succ m ih =>
    have hne : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨v, hv, hdeg⟩ := hd S hne
    let S' := S.erase v
    have hcard' : S'.card = m := by
      rw [card_erase_of_mem hv, hm, Nat.add_sub_cancel]
    have hsub_bound := ih S' hcard'
    let E_all := {e ∈ G.edgeSet | ∀ u ∈ e, u ∈ S}
    let E_old := {e ∈ G.edgeSet | ∀ u ∈ e, u ∈ S'}
    let E_v := {e ∈ E_all | v ∈ e}
    have hunion : E_all = E_old ∪ E_v := by
      ext e
      simp only [E_all, E_old, E_v, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨he, hall⟩
        by_cases hve : v ∈ e
        · exact Or.inr ⟨⟨he, hall⟩, hve⟩
        · refine Or.inl ⟨he, fun u hu => ?_⟩
          exact mem_erase.mpr ⟨fun heq => hve (heq ▸ hu), hall u hu⟩
      · rintro (⟨he, hall⟩ | ⟨h, _⟩)
        · exact ⟨he, fun u hu => mem_of_mem_erase (hall u hu)⟩
        · exact h
    have hdisj : Disjoint E_old E_v :=
      Set.disjoint_left.mpr fun _ h1 h2 =>
        (mem_erase.mp (h1.2 v h2.2)).1 rfl
    have hEv_bound : E_v.ncard ≤ (S.filter (G.Adj v)).card := by
      let img := (S.filter (G.Adj v)).image (fun w => s(v, w))
      have hsub : E_v ⊆ (img : Set (Sym2 (Fin n))) := by
        intro e he
        induction e using Sym2.inductionOn with
        | _ x y =>
          have hxy : G.Adj x y := (mem_edgeSet _).mp he.1.1
          have hmem : v = x ∨ v = y := Sym2.mem_iff.mp he.2
          rcases hmem with rfl | rfl
          · exact mem_coe.mpr (mem_image.mpr
              ⟨y, mem_filter.mpr ⟨he.1.2 y (Sym2.mem_mk_right _ _), hxy⟩, rfl⟩)
          · exact mem_coe.mpr (mem_image.mpr
              ⟨x, mem_filter.mpr ⟨he.1.2 x (Sym2.mem_mk_left _ _), hxy.symm⟩,
                Sym2.eq_swap⟩)
      calc
        E_v.ncard ≤ (img : Set (Sym2 (Fin n))).ncard := Set.ncard_le_ncard hsub (img.finite_toSet)
        _ = img.card := Set.ncard_coe_finset img
        _ ≤ (S.filter (G.Adj v)).card := card_image_le
    calc
      E_all.ncard = E_old.ncard + E_v.ncard := by
        rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
      _ ≤ d * m + d := Nat.add_le_add hsub_bound (hEv_bound.trans hdeg)
      _ = d * (m + 1) := by ring

/-- Every `d`-degenerate graph on `n` vertices has at most `d * n` edges. -/
theorem degenerate_edge_bound {n d : ℕ} {G : SimpleGraph (Fin n)}
    (hd : IsDegenerate G d) : G.edgeSet.ncard ≤ d * n := by
  have h := degenerate_edge_bound_subset hd univ
  have he : {e ∈ G.edgeSet | ∀ u ∈ e, u ∈ (univ : Finset (Fin n))} = G.edgeSet := by
    ext e; simp only [Set.mem_ofPred_eq, mem_univ, implies_true, and_true]
  rw [he, card_univ, Fintype.card_fin] at h
  exact h

private lemma degenerate_colorable_subset {n d : ℕ} {G : SimpleGraph (Fin n)}
    (hd : IsDegenerate G d) :
    ∀ S : Finset (Fin n),
      ∃ col : Fin n → Fin (d + 1), ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → col u ≠ col v := by
  intro S
  induction hm : S.card generalizing S with
  | zero =>
    have hS : S = ∅ := card_eq_zero.mp hm
    subst hS
    exact ⟨fun _ => 0, fun _ hu => (Finset.notMem_empty _ hu).elim⟩
  | succ m ih =>
    have hne : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨v, hv, hdeg⟩ := hd S hne
    let S' := S.erase v
    have hcard' : S'.card = m := by
      rw [card_erase_of_mem hv, hm, Nat.add_sub_cancel]
    obtain ⟨col, hcol⟩ := ih S' hcard'
    let used : Finset (Fin (d + 1)) := (S.filter (G.Adj v)).image col
    have hused_lt : used.card < (univ : Finset (Fin (d + 1))).card := by
      calc
        used.card ≤ (S.filter (G.Adj v)).card := card_image_le
        _ ≤ d := hdeg
        _ < d + 1 := Nat.lt_succ_self d
        _ = (univ : Finset (Fin (d + 1))).card := by rw [card_univ, Fintype.card_fin]
    have hdiff_ne : (univ \ used).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : univ ⊆ used := sdiff_eq_empty_iff_subset.mp hempty
      exact not_lt_of_ge (card_le_card hsub) hused_lt
    obtain ⟨c, hc⟩ := hdiff_ne
    have hc_not : c ∉ used := (mem_sdiff.mp hc).2
    refine ⟨Function.update col v c, ?_⟩
    intro x hx y hy hxy
    by_cases hxv : x = v
    · subst hxv
      have hyv : y ≠ x := hxy.ne.symm
      simp only [Function.update_self, Function.update_of_ne hyv]
      intro heq
      exact hc_not (mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, hxy⟩, heq.symm⟩)
    · by_cases hyv : y = v
      · subst hyv
        simp only [Function.update_self, Function.update_of_ne hxv]
        intro heq
        exact hc_not (mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hxy.symm⟩, heq⟩)
      · simp only [Function.update_of_ne hxv, Function.update_of_ne hyv]
        exact hcol x (mem_erase.mpr ⟨hxv, hx⟩) y (mem_erase.mpr ⟨hyv, hy⟩) hxy

/-- Every `d`-degenerate graph admits a proper `(d + 1)`-coloring. -/
theorem degenerate_colorable {n d : ℕ} {G : SimpleGraph (Fin n)}
    (hd : IsDegenerate G d) :
    ∃ col : Fin n → Fin (d + 1), ∀ u v, G.Adj u v → col u ≠ col v := by
  obtain ⟨col, hcol⟩ := degenerate_colorable_subset hd univ
  exact ⟨col, fun u v huv => hcol u (mem_univ u) v (mem_univ v) huv⟩

/-- Spanning subgraphs of `G` in which no vertex of `I` is isolated. -/
def noIso {n : ℕ} (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) :
    Set (SimpleGraph (Fin n)) :=
  {H | H ≤ G ∧ ∀ u ∈ I, ∃ w, H.Adj u w}

private lemma nonempty_subsets_card {α : Type*} (s : Finset α) :
    {t : Finset α | t ⊆ s ∧ t.Nonempty}.ncard = 2 ^ s.card - 1 := by
  have he : {t : Finset α | t ⊆ s ∧ t.Nonempty} = ((s.powerset.erase ∅ : Finset (Finset α)) : Set (Finset α)) := by
    ext t
    simp only [Set.mem_ofPred_eq, mem_coe, mem_erase, mem_powerset, Finset.nonempty_iff_ne_empty,
      and_comm]
  rw [he, Set.ncard_coe_finset, card_erase_of_mem (mem_powerset.mpr (empty_subset s)),
    card_powerset]

private lemma delete_inc_adj {n : ℕ} (G : SimpleGraph (Fin n)) (v x y : Fin n) :
    (G.deleteEdges (G.incidenceSet v)).Adj x y ↔ G.Adj x y ∧ x ≠ v ∧ y ≠ v := by
  rw [deleteEdges_adj]
  constructor
  · rintro ⟨hxy, hnot⟩
    refine ⟨hxy, ?_, ?_⟩
    · rintro rfl; exact hnot ⟨hxy, Sym2.mem_mk_left _ _⟩
    · rintro rfl; exact hnot ⟨hxy, Sym2.mem_mk_right _ _⟩
  · rintro ⟨hxy, hxv, hyv⟩
    refine ⟨hxy, ?_⟩
    rintro ⟨_, hmem⟩
    rcases Sym2.mem_iff.mp hmem with rfl | rfl
    · exact hxv rfl
    · exact hyv rfl

private lemma ncard_neighborSet_eq_degree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    (G.neighborSet v).ncard = G.degree v := by
  rw [← G.card_neighborFinset_eq_degree v, ← Set.ncard_coe_finset, G.coe_neighborFinset v]

private lemma delete_incidence_edge_card {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    (G.deleteEdges (G.incidenceSet v)).edgeSet.ncard + (G.neighborSet v).ncard = G.edgeSet.ncard := by
  rw [edgeSet_deleteEdges, ncard_neighborSet_eq_degree]
  have hsub : G.incidenceSet v ⊆ G.edgeSet := G.incidenceSet_subset v
  have hdeg : (G.incidenceSet v).ncard = G.degree v := by
    rw [← G.card_incidenceFinset_eq_degree v, ← Set.ncard_coe_finset, G.coe_incidenceFinset v]
  rw [← hdeg]
  exact Set.ncard_sdiff_add_ncard_of_subset hsub

private lemma delete_incidence_neighborSet_eq {n : ℕ} (G : SimpleGraph (Fin n)) {v u : Fin n}
    (hne : u ≠ v) (hno : ¬ G.Adj v u) :
    (G.deleteEdges (G.incidenceSet v)).neighborSet u = G.neighborSet u := by
  ext w
  simp only [mem_neighborSet, delete_inc_adj]
  constructor
  · exact fun h => h.1
  · intro huw
    refine ⟨huw, hne, ?_⟩
    rintro rfl
    exact hno huw.symm

private lemma noIso_insert_card {n : ℕ} (G : SimpleGraph (Fin n)) (I : Finset (Fin n))
    (v : Fin n) (hv : v ∉ I) (hind : ∀ u ∈ I, ¬ G.Adj v u) :
    (noIso G (insert v I)).ncard =
      (noIso (G.deleteEdges (G.incidenceSet v)) I).ncard * (2 ^ (G.neighborSet v).ncard - 1) := by
  let G' := G.deleteEdges (G.incidenceSet v)
  let T := {t : Finset (Fin n) | t ⊆ G.neighborFinset v ∧ t.Nonempty}
  have hT_card : T.ncard = 2 ^ (G.neighborSet v).ncard - 1 := by
    rw [nonempty_subsets_card, card_neighborFinset_eq_degree, ncard_neighborSet_eq_degree]
  rw [← hT_card, ← Set.ncard_prod]
  refine Set.ncard_congr
    (fun (H : SimpleGraph (Fin n)) _ => (H ⊓ G', H.neighborFinset v)) ?_ ?_ ?_
  · intro H ⟨hHG, hHiso⟩
    refine ⟨⟨inf_le_right, fun u hu => ?_⟩, ?_⟩
    · obtain ⟨w, huw⟩ := hHiso u (mem_insert_of_mem hu)
      have huv : u ≠ v := fun he => hv (he ▸ hu)
      have hwv : w ≠ v := fun he => hind u hu (he ▸ hHG huw).symm
      exact ⟨w, huw, (delete_inc_adj G v u w).mpr ⟨hHG huw, huv, hwv⟩⟩
    · refine ⟨?_, ?_⟩
      · intro w hw
        exact (mem_neighborFinset _ _ _).mpr (hHG ((mem_neighborFinset _ _ _).mp hw))
      · obtain ⟨w, hvw⟩ := hHiso v (mem_insert_self v I)
        exact ⟨w, (mem_neighborFinset _ _ _).mpr hvw⟩
  · intro H₁ H₂ ⟨h₁G, _⟩ ⟨h₂G, _⟩ heq
    have hinf : H₁ ⊓ G' = H₂ ⊓ G' := congrArg Prod.fst heq
    have hnb : H₁.neighborFinset v = H₂.neighborFinset v := congrArg Prod.snd heq
    ext x y
    by_cases hxv : x = v
    · subst hxv
      have := Finset.ext_iff.mp hnb y
      simpa only [mem_neighborFinset] using this
    · by_cases hyv : y = v
      · subst hyv
        have := Finset.ext_iff.mp hnb x
        rw [adj_comm, adj_comm (G := H₂)]
        simpa only [mem_neighborFinset] using this
      · have h1 : (H₁ ⊓ G').Adj x y ↔ H₁.Adj x y :=
          ⟨fun h => h.1, fun h => ⟨h, (delete_inc_adj G v x y).mpr ⟨h₁G h, hxv, hyv⟩⟩⟩
        have h2 : (H₂ ⊓ G').Adj x y ↔ H₂.Adj x y :=
          ⟨fun h => h.1, fun h => ⟨h, (delete_inc_adj G v x y).mpr ⟨h₂G h, hxv, hyv⟩⟩⟩
        rw [← h1, ← h2, hinf]
  · rintro ⟨H', t⟩ ⟨⟨hH'G', hH'iso⟩, ⟨htsub, htne⟩⟩
    let H : SimpleGraph (Fin n) :=
      { Adj := fun x y => H'.Adj x y ∨ (x = v ∧ y ∈ t) ∨ (y = v ∧ x ∈ t)
        symm := ⟨by
          rintro x y (h | ⟨rfl, hy⟩ | ⟨rfl, hx⟩)
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr ⟨rfl, hy⟩)
          · exact Or.inr (Or.inl ⟨rfl, hx⟩)⟩
        loopless := ⟨by
          rintro x (h | ⟨rfl, hx⟩ | ⟨rfl, hx⟩)
          · exact h.ne rfl
          · exact ((mem_neighborFinset _ _ _).mp (htsub hx)).ne rfl
          · exact ((mem_neighborFinset _ _ _).mp (htsub hx)).ne rfl⟩ }
    have hHG : H ≤ G := by
      rintro x y (h | ⟨rfl, hy⟩ | ⟨rfl, hx⟩)
      · exact (hH'G' h).1
      · exact (mem_neighborFinset _ _ _).mp (htsub hy)
      · exact ((mem_neighborFinset _ _ _).mp (htsub hx)).symm
    have hHiso : ∀ u ∈ insert v I, ∃ w, H.Adj u w := by
      intro u hu
      rcases mem_insert.mp hu with rfl | huI
      · obtain ⟨w, hw⟩ := htne
        exact ⟨w, Or.inr (Or.inl ⟨rfl, hw⟩)⟩
      · obtain ⟨w, hw⟩ := hH'iso u huI
        exact ⟨w, Or.inl hw⟩
    refine ⟨H, ⟨hHG, hHiso⟩, Prod.ext ?_ ?_⟩
    · ext x y
      constructor
      · rintro ⟨h | ⟨rfl, _⟩ | ⟨rfl, _⟩, hg'⟩
        · exact h
        · exact (((delete_inc_adj G x x y).mp hg').2.1 rfl).elim
        · exact (((delete_inc_adj G y x y).mp hg').2.2 rfl).elim
      · intro h
        exact ⟨Or.inl h, hH'G' h⟩
    · ext y
      simp only [mem_neighborFinset]
      constructor
      · rintro (h | ⟨_, hy⟩ | ⟨rfl, hy⟩)
        · exact (((delete_inc_adj G v v y).mp (hH'G' h)).2.1 rfl).elim
        · exact hy
        · exact (((mem_neighborFinset _ _ _).mp (htsub hy)).ne rfl).elim
      · intro hy
        exact Or.inr (Or.inl ⟨rfl, hy⟩)

private lemma factor_mono {d k : ℕ} (hdk : d ≤ k) :
    (2 ^ d - 1) * 2 ^ k ≤ 2 ^ d * (2 ^ k - 1) := by
  have hd_pos : 1 ≤ 2 ^ d := Nat.two_pow_pos d
  have hk_pos : 1 ≤ 2 ^ k := Nat.two_pow_pos k
  have hle : 2 ^ d ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hdk
  rw [Nat.sub_mul, Nat.mul_sub, Nat.one_mul, Nat.mul_one, mul_comm (2 ^ d) (2 ^ k)]
  omega

private lemma noIso_bound {n k : ℕ} :
    ∀ (I : Finset (Fin n)) (G : SimpleGraph (Fin n)),
      (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) →
      (∀ v ∈ I, (G.neighborSet v).ncard ≤ k) →
      (noIso G I).ncard * (2 ^ k) ^ I.card ≤ 2 ^ G.edgeSet.ncard * (2 ^ k - 1) ^ I.card := by
  intro I
  induction I using Finset.induction_on with
  | empty =>
    intro G _ _
    have he : noIso G ∅ = {H : SimpleGraph (Fin n) | H ≤ G} := by
      ext H; simp only [noIso, Set.mem_ofPred_eq, Finset.notMem_empty, IsEmpty.forall_iff,
        implies_true, and_true]
    rw [he, all_count, card_empty, pow_zero, pow_zero, mul_one]
  | @insert v I hv ih =>
    intro G hind hdeg
    have hv_no : ∀ u ∈ I, ¬ G.Adj v u :=
      fun u hu => hind v (mem_insert_self v I) u (mem_insert_of_mem hu)
    let G' := G.deleteEdges (G.incidenceSet v)
    have hstep := noIso_insert_card G I v hv hv_no
    have hind' : ∀ u ∈ I, ∀ w ∈ I, ¬ G'.Adj u w :=
      fun u hu w hw h => hind u (mem_insert_of_mem hu) w (mem_insert_of_mem hw) h.1
    have hdeg' : ∀ u ∈ I, (G'.neighborSet u).ncard ≤ k := by
      intro u hu
      have heq := delete_incidence_neighborSet_eq G (fun he : u = v => hv (he ▸ hu)) (hv_no u hu)
      rw [heq]
      exact hdeg u (mem_insert_of_mem hu)
    have hih := ih G' hind' hdeg'
    have hfac := factor_mono (hdeg v (mem_insert_self v I))
    have hedge := delete_incidence_edge_card G v
    rw [hstep, card_insert_of_notMem hv, pow_succ, pow_succ]
    calc
      (noIso G' I).ncard * (2 ^ (G.neighborSet v).ncard - 1) * ((2 ^ k) ^ I.card * 2 ^ k)
          = ((noIso G' I).ncard * (2 ^ k) ^ I.card) *
              ((2 ^ (G.neighborSet v).ncard - 1) * 2 ^ k) := by ring
      _ ≤ (2 ^ G'.edgeSet.ncard * (2 ^ k - 1) ^ I.card) *
            (2 ^ (G.neighborSet v).ncard * (2 ^ k - 1)) :=
          Nat.mul_le_mul hih hfac
      _ = 2 ^ (G'.edgeSet.ncard + (G.neighborSet v).ncard) *
            ((2 ^ k - 1) ^ I.card * (2 ^ k - 1)) := by
          rw [pow_add]; ring
      _ = 2 ^ G.edgeSet.ncard * ((2 ^ k - 1) ^ I.card * (2 ^ k - 1)) := by rw [hedge]

/-- Exact integer bound from isolating vertices of an independent set `I` of max degree `≤ k`. -/
theorem indep_isolated_bound {n k : ℕ} (G : SimpleGraph (Fin n)) (hn : 2 ≤ n)
    (I : Finset (Fin n))
    (hind : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)
    (hdeg : ∀ v ∈ I, G.degree v ≤ k) :
    connectingCount G * (2 ^ k) ^ I.card ≤ 2 ^ G.edgeSet.ncard * (2 ^ k - 1) ^ I.card := by
  have hsub : {H : SimpleGraph (Fin n) | H ≤ G ∧ H.Connected} ⊆ noIso G I := by
    intro H ⟨hHG, hconn⟩
    refine ⟨hHG, fun u _ => ?_⟩
    let x : Fin n := if u.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hne : u ≠ x := by
      intro he
      have hv := congrArg Fin.val he
      by_cases h0 : u.val = 0
      · have hx1 : x.val = 1 := by simp [x, h0]
        omega
      · have hx0 : x.val = 0 := by simp [x, h0]
        omega
    obtain ⟨w⟩ := hconn u x
    have hwalk : ∀ {a b : Fin n} (_ : H.Walk a b), a ≠ b → ∃ y, H.Adj a y := by
      intro a b p hab
      cases p with
      | nil => exact (hab rfl).elim
      | cons hadj _ => exact ⟨_, hadj⟩
    exact hwalk w hne
  have hcc_le : connectingCount G ≤ (noIso G I).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  have hdeg' : ∀ v ∈ I, (G.neighborSet v).ncard ≤ k := by
    intro v hv
    rw [ncard_neighborSet_eq_degree]
    exact hdeg v hv
  exact (Nat.mul_le_mul_right _ hcc_le).trans (noIso_bound I G hind hdeg')

private lemma bernoulli_nat (t j : ℕ) : (t + j) * t ^ j ≤ t * (t + 1) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      (t + (j + 1)) * t ^ (j + 1)
          ≤ (t + (j + 1)) * t ^ (j + 1) + j * t ^ j := Nat.le_add_right _ _
      _ = (t + 1) * ((t + j) * t ^ j) := by ring
      _ ≤ (t + 1) * (t * (t + 1) ^ j) := Nat.mul_le_mul_left (t + 1) ih
      _ = t * (t + 1) ^ (j + 1) := by ring

private lemma two_mul_pred_pow_lt_pow {m : ℕ} (hm : 1 ≤ m) :
    2 * (m - 1) ^ m < m ^ m := by
  cases m with
  | zero => omega
  | succ t =>
    simp only [Nat.add_sub_cancel]
    by_cases ht : t = 0
    · subst ht; decide
    · have hb := bernoulli_nat t t
      have h2t : 2 * t ^ t ≤ (t + 1) ^ t := by
        have hpos : 0 < t := Nat.pos_of_ne_zero ht
        have : t * (2 * t ^ t) ≤ t * (t + 1) ^ t := by
          calc
            t * (2 * t ^ t) = (t + t) * t ^ t := by ring
            _ ≤ t * (t + 1) ^ t := hb
        exact Nat.le_of_mul_le_mul_left this hpos
      calc
        2 * t ^ (t + 1) = t * (2 * t ^ t) := by rw [pow_succ]; ring
        _ ≤ t * (t + 1) ^ t := Nat.mul_le_mul_left t h2t
        _ < (t + 1) * (t + 1) ^ t := by
          exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self t) (Nat.pow_pos (Nat.succ_pos t))
        _ = (t + 1) ^ (t + 1) := by rw [pow_succ']

/-- In any half-connected graph, every independent set of vertices of degree `≤ k`
has strictly fewer than `2 ^ k` vertices. -/
theorem indep_card_lt_pow2 {n k : ℕ} {G : SimpleGraph (Fin n)}
    (hhalf : IsHalfConnected G) (I : Finset (Fin n))
    (hind : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)
    (hdeg : ∀ v ∈ I, G.degree v ≤ k) :
    I.card < 2 ^ k := by
  have hn : 2 ≤ n := half_connected_two_le_order hhalf
  have hbound := indep_isolated_bound G hn I hind hdeg
  have hmul : 2 ^ G.edgeSet.ncard * (2 ^ k) ^ I.card ≤
      2 ^ G.edgeSet.ncard * (2 * (2 ^ k - 1) ^ I.card) := by
    calc
      2 ^ G.edgeSet.ncard * (2 ^ k) ^ I.card
          = 2 * connectingCount G * (2 ^ k) ^ I.card := by rw [← hhalf]
      _ = 2 * (connectingCount G * (2 ^ k) ^ I.card) := by ring
      _ ≤ 2 * (2 ^ G.edgeSet.ncard * (2 ^ k - 1) ^ I.card) := Nat.mul_le_mul_left 2 hbound
      _ = 2 ^ G.edgeSet.ncard * (2 * (2 ^ k - 1) ^ I.card) := by ring
  have hcancel : (2 ^ k) ^ I.card ≤ 2 * (2 ^ k - 1) ^ I.card :=
    Nat.le_of_mul_le_mul_left hmul (Nat.two_pow_pos _)
  by_contra hge
  push Not at hge
  have hbase : 2 * (2 ^ k - 1) ^ (2 ^ k) < (2 ^ k) ^ (2 ^ k) :=
    two_mul_pred_pow_lt_pow (Nat.two_pow_pos k)
  have hextra : (2 ^ k - 1) ^ (I.card - 2 ^ k) ≤ (2 ^ k) ^ (I.card - 2 ^ k) :=
    Nat.pow_le_pow_left (Nat.sub_le _ _) _
  have hstrict : 2 * (2 ^ k - 1) ^ I.card < (2 ^ k) ^ I.card := by
    have hsplit : I.card = 2 ^ k + (I.card - 2 ^ k) := (Nat.add_sub_cancel' hge).symm
    rw [hsplit, pow_add, pow_add]
    calc
      2 * ((2 ^ k - 1) ^ (2 ^ k) * (2 ^ k - 1) ^ (I.card - 2 ^ k))
          = (2 * (2 ^ k - 1) ^ (2 ^ k)) * (2 ^ k - 1) ^ (I.card - 2 ^ k) := by ring
      _ < (2 ^ k) ^ (2 ^ k) * (2 ^ k) ^ (I.card - 2 ^ k) := by
        by_cases hz : (2 ^ k - 1) ^ (I.card - 2 ^ k) = 0
        · rw [hz, mul_zero]
          exact Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos k)) (Nat.pow_pos (Nat.two_pow_pos k))
        · exact lt_of_lt_of_le
            (Nat.mul_lt_mul_of_pos_right hbase (Nat.pos_of_ne_zero hz))
            (Nat.mul_le_mul_left _ hextra)
  omega

private lemma pigeonhole_color_class {n q : ℕ} (hq : 0 < q) (S : Finset (Fin n))
    (col : Fin n → Fin q) :
    ∃ c : Fin q, S.card ≤ q * (S.filter (fun v => col v = c)).card := by
  have hsum : ∑ c : Fin q, (S.filter (fun v => col v = c)).card = S.card := by
    have := Finset.sum_card_fiberwise_eq_card_filter S (univ : Finset (Fin q)) col
    simpa only [mem_univ, filter_true] using this
  obtain ⟨c, _, hmax⟩ :=
    (univ : Finset (Fin q)).exists_max_image (fun c => (S.filter (fun v => col v = c)).card)
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hq⟩⟩)
  refine ⟨c, ?_⟩
  calc
    S.card = ∑ c' : Fin q, (S.filter (fun v => col v = c')).card := hsum.symm
    _ ≤ ∑ _c' : Fin q, (S.filter (fun v => col v = c)).card :=
      Finset.sum_le_sum (fun c' _ => hmax c' (mem_univ c'))
    _ = q * (S.filter (fun v => col v = c)).card := by
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- Explicit order upper bound for sparse properly `q`-colorable half-connected graphs.
If `|E(G)| ≤ c * n`, `G` admits a proper `q`-coloring, and `IsHalfConnected G`, then
`n < q * (2 * c + 1) * 2 ^ (2 * c)` (tighter than `q * (2 * c + 2) * 2 ^ (2 * c + 1)`). -/
theorem sparse_colorable_order_bound {n c q : ℕ} {G : SimpleGraph (Fin n)}
    (hedge : G.edgeSet.ncard ≤ c * n)
    (hcol : ∃ col : Fin n → Fin q, ∀ u v, G.Adj u v → col u ≠ col v)
    (hhalf : IsHalfConnected G) :
    n < q * (2 * c + 1) * 2 ^ (2 * c) := by
  have hn : 2 ≤ n := half_connected_two_le_order hhalf
  obtain ⟨col, hprop⟩ := hcol
  have hq : 0 < q := by
    have := (col ⟨0, by omega⟩).isLt
    omega
  let k := 2 * c
  let S := univ.filter (fun v : Fin n => G.degree v ≤ k)
  let T := univ.filter (fun v : Fin n => ¬ G.degree v ≤ k)
  have hpart : S.card + T.card = n := by
    have := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Fin n))) (p := fun v => G.degree v ≤ k)
    rwa [card_univ, Fintype.card_fin] at this
  have hsum_deg : ∑ v : Fin n, G.degree v = 2 * G.edgeSet.ncard := by
    have h := G.sum_degrees_eq_twice_card_edges
    rw [edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h
    exact h
  have hT_bound : (k + 1) * T.card ≤ 2 * c * n := by
    calc
      (k + 1) * T.card = ∑ _v ∈ T, (k + 1) := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ T, G.degree v :=
        Finset.sum_le_sum (fun v hv => by have := (mem_filter.mp hv).2; omega)
      _ ≤ ∑ v : Fin n, G.degree v :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = 2 * G.edgeSet.ncard := hsum_deg
      _ ≤ 2 * (c * n) := Nat.mul_le_mul_left 2 hedge
      _ = 2 * c * n := by ring
  have hS_bound : n ≤ (k + 1) * S.card := by
    have hmul : (k + 1) * S.card + (k + 1) * T.card = (k + 1) * n := by
      rw [← Nat.mul_add, hpart]
    have hk_eq : k = 2 * c := rfl
    nlinarith
  obtain ⟨c0, hc0⟩ := pigeonhole_color_class hq S col
  let I := S.filter (fun v => col v = c0)
  have hind : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v := by
    intro u hu v hv huv
    exact hprop u v huv ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
  have hdeg : ∀ v ∈ I, G.degree v ≤ k :=
    fun v hv => (mem_filter.mp (mem_filter.mp hv).1).2
  have hI_lt : I.card < 2 ^ k := indep_card_lt_pow2 hhalf I hind hdeg
  have hn_le : n ≤ q * (k + 1) * I.card := by
    calc
      n ≤ (k + 1) * S.card := hS_bound
      _ ≤ (k + 1) * (q * I.card) := Nat.mul_le_mul_left (k + 1) hc0
      _ = q * (k + 1) * I.card := by ring
  have hqpos : 0 < q * (k + 1) := Nat.mul_pos hq (Nat.succ_pos k)
  exact lt_of_le_of_lt hn_le (Nat.mul_lt_mul_of_pos_left hI_lt hqpos)

/-- Every `d`-degenerate half-connected graph has strictly fewer than
`(d + 1) * (2 * d + 1) * 2 ^ (2 * d)` vertices. -/
theorem degenerate_order_bound {n d : ℕ} {G : SimpleGraph (Fin n)}
    (hd : IsDegenerate G d) (hhalf : IsHalfConnected G) :
    n < (d + 1) * (2 * d + 1) * 2 ^ (2 * d) :=
  sparse_colorable_order_bound (degenerate_edge_bound hd) (degenerate_colorable hd) hhalf

/-- Every half-connected graph with maximum degree `≤ Δ` has strictly fewer than
`(Δ + 1) * 2 ^ Δ` vertices. -/
theorem max_degree_order_bound {n Δ : ℕ} {G : SimpleGraph (Fin n)}
    (hΔ : ∀ v, G.degree v ≤ Δ) (hhalf : IsHalfConnected G) :
    n < (Δ + 1) * 2 ^ Δ := by
  have hd : IsDegenerate G Δ := fun S ⟨v, hv⟩ => by
    refine ⟨v, hv, ?_⟩
    calc
      (S.filter (G.Adj v)).card ≤ (G.neighborFinset v).card :=
        card_le_card (fun w hw => (mem_neighborFinset _ _ _).mpr (mem_filter.mp hw).2)
      _ = G.degree v := card_neighborFinset_eq_degree _ _
      _ ≤ Δ := hΔ v
  obtain ⟨col, hprop⟩ := degenerate_colorable hd
  obtain ⟨c0, hc0⟩ := pigeonhole_color_class (Nat.succ_pos Δ) (univ : Finset (Fin n)) col
  let I := (univ : Finset (Fin n)).filter (fun v => col v = c0)
  have hind : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v :=
    fun u hu v hv huv => hprop u v huv ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
  have hI_lt : I.card < 2 ^ Δ := indep_card_lt_pow2 hhalf I hind (fun v _ => hΔ v)
  rw [card_univ, Fintype.card_fin] at hc0
  exact lt_of_le_of_lt hc0 (Nat.mul_lt_mul_of_pos_left hI_lt (Nat.succ_pos Δ))

/-- Every 2-degenerate half-connected graph (e.g. outerplanar, series-parallel, 2-tree)
has strictly fewer than `240` vertices. -/
theorem two_degenerate_order_bound {n : ℕ} {G : SimpleGraph (Fin n)}
    (hd : IsDegenerate G 2) (hhalf : IsHalfConnected G) : n < 240 := by
  have h := degenerate_order_bound hd hhalf
  omega

/-- Every 5-degenerate half-connected graph has strictly fewer than `67584` vertices. -/
theorem five_degenerate_order_bound {n : ℕ} {G : SimpleGraph (Fin n)}
    (hd : IsDegenerate G 5) (hhalf : IsHalfConnected G) : n < 67584 := by
  have h := degenerate_order_bound hd hhalf
  omega

/-- Every 5-degenerate half-connected graph with at most `3n` edges (covering all
planar graphs without invoking the Four Color Theorem) has strictly fewer than `2688` vertices. -/
theorem planar_bound_order_bound {n : ℕ} {G : SimpleGraph (Fin n)}
    (hd : IsDegenerate G 5) (hedge : G.edgeSet.ncard ≤ 3 * n) (hhalf : IsHalfConnected G) :
    n < 2688 := by
  have h := sparse_colorable_order_bound hedge (degenerate_colorable hd) hhalf
  omega

#print axioms half_connected_two_le_order
#print axioms degenerate_edge_bound
#print axioms degenerate_colorable
#print axioms indep_isolated_bound
#print axioms indep_card_lt_pow2
#print axioms sparse_colorable_order_bound
#print axioms degenerate_order_bound
#print axioms max_degree_order_bound
#print axioms two_degenerate_order_bound
#print axioms five_degenerate_order_bound
#print axioms planar_bound_order_bound
end OMA.S_half_connected_spanning_subgraphs.Degenerate
