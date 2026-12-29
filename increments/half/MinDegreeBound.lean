import GeneralStructure

/-! Universal minimum-degree upper bound for half-connected graphs:
every graph `G : SimpleGraph (Fin n)` (`n ≥ 1`) satisfying
`∀ v, n + 4 ≤ 2 * G.degree v` (i.e. `δ(G) ≥ (n + 4) / 2`) has all-terminal
reliability at least `5/8 > 1/2`, and therefore is never half-connected.
Equivalently, every half-connected graph on `Fin n` has a vertex of degree
`< (n + 4) / 2`.

Main results:
* `min_deg_rel_ge_five_eighths`: for `1 ≤ n`, if `∀ v : Fin n, n + 4 ≤ 2 * G.degree v`,
  then `5 * 2 ^ G.edgeSet.ncard ≤ 8 * connectingCount G`.
* `min_deg_gt_half`: for `1 ≤ n`, if `∀ v : Fin n, n + 4 ≤ 2 * G.degree v`, then
  `2 ^ G.edgeSet.ncard < 2 * connectingCount G` and `¬ IsHalfConnected G`.
* `half_min_deg_lt`: every half-connected graph on `Fin n` has a vertex `v`
  with `2 * G.degree v < n + 4`. -/
namespace OMA.S_half_connected_spanning_subgraphs.MinDegreeBound
open SimpleGraph Finset Degenerate Structure
open scoped Classical

private lemma cutEdges_card_ge {n : ℕ} (G : SimpleGraph (Fin n))
    (A : Finset (Fin n)) {d : ℕ} (hdeg : ∀ v : Fin n, d ≤ G.degree v)
    (hAd : A.card ≤ d + 1) :
    A.card * (d + 1 - A.card) ≤ (cutEdges G A).ncard := by
  have hcard_each (x : A) :
      d + 1 - A.card ≤ Fintype.card {y : Fin n // y ∈ Aᶜ ∧ G.Adj x.1 y} := by
    have hsub : G.neighborFinset x.1 ⊆ (A.erase x.1) ∪ (G.neighborFinset x.1 ∩ Aᶜ) := by
      intro y hy
      by_cases hyA : y ∈ A
      · refine mem_union_left _ (mem_erase.mpr ⟨?_, hyA⟩)
        intro heq; subst heq
        exact (mem_neighborFinset G x.1 x.1).mp hy |>.ne rfl
      · exact mem_union_right _ (mem_inter.mpr ⟨hy, mem_compl.mpr hyA⟩)
    have hle1 : G.degree x.1 ≤ (A.erase x.1).card + (G.neighborFinset x.1 ∩ Aᶜ).card := by
      rw [← card_neighborFinset_eq_degree]
      exact (card_le_card hsub).trans (card_union_le _ _)
    have hxA : (A.erase x.1).card = A.card - 1 := card_erase_of_mem x.2
    have hA_pos : 1 ≤ A.card := card_pos.mpr ⟨x.1, x.2⟩
    have hfc : Fintype.card {y : Fin n // y ∈ Aᶜ ∧ G.Adj x.1 y} = (G.neighborFinset x.1 ∩ Aᶜ).card := by
      rw [Fintype.card_subtype]
      congr 1; ext y
      simp only [mem_filter, mem_univ, true_and, mem_inter, mem_neighborFinset]
      exact and_comm
    have hdx := hdeg x.1
    omega
  have hcard_pairs : A.card * (d + 1 - A.card) ≤
      Fintype.card (Σ x : A, {y : Fin n // y ∈ Aᶜ ∧ G.Adj x.1 y}) := by
    rw [Fintype.card_sigma]
    calc
      A.card * (d + 1 - A.card) = ∑ _x : A, (d + 1 - A.card) := by
        rw [sum_const, card_univ, Fintype.card_coe, smul_eq_mul]
      _ ≤ ∑ x : A, Fintype.card {y : Fin n // y ∈ Aᶜ ∧ G.Adj x.1 y} :=
        sum_le_sum (fun x _ => hcard_each x)
  refine hcard_pairs.trans ?_
  rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
  refine Set.ncard_le_ncard_of_injOn (fun p => s(p.1.1, p.2.1)) ?_ ?_ (Set.toFinite _)
  · rintro ⟨⟨x, hx⟩, ⟨y, hyc, hxy⟩⟩ _
    refine ⟨(mem_edgeSet _).mpr hxy, ⟨x, hx, Sym2.mem_mk_left _ _⟩,
      ⟨y, hyc, Sym2.mem_mk_right _ _⟩⟩
  · rintro ⟨⟨x1, hx1⟩, ⟨y1, hyc1, _⟩⟩ _ ⟨⟨x2, hx2⟩, ⟨y2, hyc2, _⟩⟩ _ heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨_, hyx⟩
    · rfl
    · have hyx' : y1 = x2 := hyx
      exfalso
      exact (mem_compl.mp hyc1) (hyx' ▸ hx2)

private lemma exists_small_comp_of_not_connected {n : ℕ} (hn : 2 ≤ n)
    {F : SimpleGraph (Fin n)} (hnc : ¬ F.Connected) :
    ∃ A : Finset (Fin n), 1 ≤ A.card ∧ 2 * A.card ≤ n ∧
      ∀ x ∈ A, ∀ y ∈ Aᶜ, ¬ F.Adj x y := by
  let : Fintype F.ConnectedComponent := Fintype.ofFinite _
  have htwo : 2 ≤ Fintype.card F.ConnectedComponent := by
    by_contra hlt
    apply hnc
    refine (connected_iff_exists_forall_reachable F).mpr ⟨⟨0, by omega⟩, fun z => ?_⟩
    exact ConnectedComponent.exact (by
      have hcard : Fintype.card F.ConnectedComponent = 1 := by
        have hpos : 0 < Fintype.card F.ConnectedComponent :=
          Fintype.card_pos_iff.mpr ⟨F.connectedComponentMk ⟨0, by omega⟩⟩
        omega
      have : Subsingleton F.ConnectedComponent := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact Subsingleton.elim _ _)
  let compSet (C : F.ConnectedComponent) : Finset (Fin n) :=
    univ.filter (fun x => F.connectedComponentMk x = C)
  obtain ⟨C0, _, hC0_min⟩ := Finset.exists_min_image (univ : Finset F.ConnectedComponent)
    (fun C => (compSet C).card) ⟨F.connectedComponentMk ⟨0, by omega⟩, mem_univ _⟩
  have hsum_comps : ∑ C : F.ConnectedComponent, (compSet C).card = n := by
    have he := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n)))
      (t := (univ : Finset F.ConnectedComponent)) (f := F.connectedComponentMk) (fun _ _ => mem_univ _)
    simpa [compSet] using he.symm
  have htwo_mul : 2 * (compSet C0).card ≤ n := by
    have hex_ne : ∃ C1 : F.ConnectedComponent, C1 ≠ C0 := by
      by_contra hall
      push Not at hall
      have : Fintype.card F.ConnectedComponent ≤ 1 :=
        Fintype.card_le_one_iff_subsingleton.mpr ⟨fun a b => (hall a).trans (hall b).symm⟩
      omega
    obtain ⟨C1, hC1_ne⟩ := hex_ne
    have hle1 : (compSet C0).card ≤ (compSet C1).card := hC0_min C1 (mem_univ _)
    have hsum_pair : (compSet C0).card + (compSet C1).card ≤
        ∑ C : F.ConnectedComponent, (compSet C).card := by
      have hsub : ({C0, C1} : Finset F.ConnectedComponent) ⊆ univ := subset_univ _
      have hle_s := sum_le_sum_of_subset (f := fun C => (compSet C).card) hsub
      rw [sum_pair hC1_ne.symm] at hle_s
      exact hle_s
    omega
  have hpos : 1 ≤ (compSet C0).card := by
    obtain ⟨x, hx⟩ := C0.exists_rep
    exact card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
  refine ⟨compSet C0, hpos, htwo_mul, fun x hx y hy hxy => ?_⟩
  have hx' : F.connectedComponentMk x = C0 := (mem_filter.mp hx).2
  have hy' : F.connectedComponentMk y ≠ C0 := by
    intro heq
    exact (mem_compl.mp hy) (mem_filter.mpr ⟨mem_univ _, heq⟩)
  exact hy' ((ConnectedComponent.sound hxy.reachable.symm).trans hx')

private lemma sixteen_mul_le_three_pow {n d : ℕ} (hn : 6 ≤ n) (hd : n + 4 ≤ 2 * d) :
    16 * n ≤ 3 * 2 ^ d := by
  have hd_ge : (n + 5) / 2 ≤ d := by omega
  refine le_trans ?_ (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hd_ge))
  clear hd hd_ge d
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h8 : n < 8
    · have h67 : n = 6 ∨ n = 7 := by omega
      rcases h67 with rfl | rfl <;> decide
    · have ih2 := ih (n - 2) (by omega) (by omega)
      have hpow : 2 ^ ((n + 5) / 2) = 2 * 2 ^ ((n - 2 + 5) / 2) := by
        rw [show (n + 5) / 2 = (n - 2 + 5) / 2 + 1 by omega, pow_succ']
      omega

private lemma two_mul_n_pred_le_pow {n : ℕ} (hn : 6 ≤ n) :
    2 * n * (n - 1) ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn6 : n < 6
    · have : n + 1 = 6 := by omega
      rw [this]; decide
    · have ih' := ih (by omega)
      rw [pow_succ']
      have hsub1 : n + 1 - 1 = n := by omega
      have hsub2 : 1 ≤ n := by omega
      have h3n : n * (n + 1) ≤ 2 * (n * (n - 1)) := by zify [hsub2]; nlinarith
      rw [hsub1]
      nlinarith

private lemma sixteen_pow_le_two_pow_mid {n : ℕ} (hn : 6 ≤ n) :
    16 * 2 ^ n ≤ 2 * 2 ^ ((3 * n) / 2) := by
  have h1 : 16 * 2 ^ n = 2 ^ (n + 4) := by rw [pow_add]; norm_num; ring
  have h2 : 2 * 2 ^ ((3 * n) / 2) = 2 ^ ((3 * n) / 2 + 1) := by rw [pow_succ']
  rw [h1, h2]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Every graph on `Fin n` (`1 ≤ n`) with minimum degree `≥ (n + 4) / 2` has
all-terminal reliability at least `5 / 8`. -/
theorem min_deg_rel_ge_five_eighths {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    (hdeg : ∀ v : Fin n, n + 4 ≤ 2 * G.degree v) :
    5 * 2 ^ G.edgeSet.ncard ≤ 8 * connectingCount G := by
  have hn6 : 6 ≤ n := by
    by_contra hlt
    have hv := hdeg ⟨0, hn⟩
    have hle : G.degree ⟨0, hn⟩ ≤ n - 1 := by
      rw [← card_neighborFinset_eq_degree]
      have hsub : G.neighborFinset ⟨0, hn⟩ ⊆ univ.erase ⟨0, hn⟩ := fun y hy =>
        mem_erase.mpr ⟨((mem_neighborFinset G ⟨0, hn⟩ y).mp hy).ne', mem_univ y⟩
      have hcard := card_le_card hsub
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hcard
      exact hcard
    omega
  let d := (n + 5) / 2
  have hd_le : ∀ v : Fin n, d ≤ G.degree v := fun v => by have := hdeg v; omega
  have hd_ge5 : 5 ≤ d := by omega
  have h2d : n + 4 ≤ 2 * d := by omega
  let m := G.edgeSet.ncard
  let Conn := {F : SimpleGraph (Fin n) | F ≤ G ∧ F.Connected}
  let Disconn := {F : SimpleGraph (Fin n) | F ≤ G ∧ ¬ F.Connected}
  have hpart : Conn.ncard + Disconn.ncard = 2 ^ m := by
    have hdisj : Disjoint Conn Disconn := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
    have hunion : Conn ∪ Disconn = {F : SimpleGraph (Fin n) | F ≤ G} := by
      ext F; simp only [Conn, Disconn, Set.mem_union, Set.mem_ofPred_eq]; tauto
    rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion, all_subgraphs_card]
  let Cuts := univ.filter (fun A : Finset (Fin n) => 1 ≤ A.card ∧ 2 * A.card ≤ n)
  let Bad (A : Finset (Fin n)) := {F : SimpleGraph (Fin n) | F ≤ G ∧ ∀ x ∈ A, ∀ y ∈ Aᶜ, ¬ F.Adj x y}
  have hcov : Disconn ⊆ ⋃ A ∈ Cuts, Bad A := by
    intro F ⟨hFG, hFnc⟩
    obtain ⟨A, hA1, hA2, hno⟩ := exists_small_comp_of_not_connected (by omega) hFnc
    exact Set.mem_biUnion (mem_filter.mpr ⟨mem_univ A, hA1, hA2⟩) ⟨hFG, hno⟩
  have hcut_le_m (A : Finset (Fin n)) : (cutEdges G A).ncard ≤ m := by
    refine Set.ncard_le_ncard (fun e he => he.1) (Set.toFinite _)
  have hBad_card (A : Finset (Fin n)) (hA : A ∈ Cuts) :
      (Bad A).ncard ≤ 2 ^ (m - A.card * (d + 1 - A.card)) := by
    have hA_card := (mem_filter.mp hA).2
    have hAd : A.card ≤ d + 1 := by omega
    have hce := cutEdges_card_ge G A hd_le hAd
    let restE := G.edgeSet \ cutEdges G A
    have hrest_card : restE.ncard = m - (cutEdges G A).ncard :=
      Set.ncard_sdiff (fun _ he => he.1) (Set.toFinite _)
    have hbij : (Bad A).ncard = restE.powerset.ncard := by
      refine Set.ncard_congr (fun F _ => F.edgeSet) ?_ ?_ ?_
      · intro F ⟨hFG, hno⟩ e he
        refine ⟨edgeSet_mono hFG he, fun hcut => ?_⟩
        induction e using Sym2.inductionOn with
        | _ x y =>
          have hxy : F.Adj x y := (mem_edgeSet _).mp he
          obtain ⟨a, ha, hae⟩ := hcut.2.1
          obtain ⟨b, hb, hbe⟩ := hcut.2.2
          rcases Sym2.mem_iff.mp hae with rfl | rfl <;>
          rcases Sym2.mem_iff.mp hbe with rfl | rfl
          · exact (mem_compl.mp hb) ha
          · exact hno a ha b hb hxy
          · exact hno a ha b hb hxy.symm
          · exact (mem_compl.mp hb) ha
      · exact fun _ _ _ _ h => edgeSet_injective h
      · intro S hS
        have hs : S ⊆ restE := hS
        have heq : (fromEdgeSet S).edgeSet = S := by
          rw [edgeSet_fromEdgeSet]
          exact Set.ext fun e => ⟨fun h => h.1, fun h => ⟨h, G.not_isDiag_of_mem_edgeSet (hs h).1⟩⟩
        have hS_sub : (fromEdgeSet S).edgeSet ⊆ G.edgeSet := fun e he => (hs (heq ▸ he)).1
        refine ⟨fromEdgeSet S, ⟨edgeSet_subset_edgeSet.mp hS_sub, ?_⟩, heq⟩
        intro x hx y hy hadj
        have hmem : s(x, y) ∈ S := heq ▸ (mem_edgeSet _).mpr hadj
        have hnot_cut := (hs hmem).2
        apply hnot_cut
        exact ⟨(hs hmem).1, ⟨x, hx, Sym2.mem_mk_left _ _⟩, ⟨y, hy, Sym2.mem_mk_right _ _⟩⟩
    rw [hbij, Set.ncard_powerset, hrest_card]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hsum_bound : Disconn.ncard ≤ ∑ A ∈ Cuts, 2 ^ (m - A.card * (d + 1 - A.card)) := by
    calc
      Disconn.ncard ≤ (⋃ A ∈ Cuts, Bad A).ncard := Set.ncard_le_ncard hcov (Set.toFinite _)
      _ ≤ ∑ A ∈ Cuts, (Bad A).ncard := by
        induction Cuts using Finset.induction_on with
        | empty => simp
        | @insert A S hA ih =>
          rw [Finset.set_biUnion_insert, sum_insert hA]
          exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
      _ ≤ ∑ A ∈ Cuts, 2 ^ (m - A.card * (d + 1 - A.card)) :=
        sum_le_sum (fun A hA => hBad_card A hA)
  let g := fun A : Finset (Fin n) => 2 ^ (m - A.card * (d + 1 - A.card))
  let C1 := Cuts.filter (fun A => A.card = 1)
  let C2 := Cuts.filter (fun A => A.card = 2)
  let Cmid := Cuts.filter (fun A => 3 ≤ A.card)
  have hsplit : ∑ A ∈ Cuts, g A ≤ (∑ A ∈ C1, g A) + (∑ A ∈ C2, g A) + ∑ A ∈ Cmid, g A := by
    have hsub : Cuts ⊆ (C1 ∪ C2) ∪ Cmid := by
      intro A hA
      have hAc := (mem_filter.mp hA).2
      by_cases h1 : A.card = 1
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hA, h1⟩))
      · by_cases h2 : A.card = 2
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hA, h2⟩))
        · exact mem_union_right _ (mem_filter.mpr ⟨hA, by omega⟩)
    have hsum_union (S1 S2 : Finset (Finset (Fin n))) :
        ∑ A ∈ S1 ∪ S2, g A ≤ (∑ A ∈ S1, g A) + ∑ A ∈ S2, g A := by
      have h := Finset.sum_union_inter (s₁ := S1) (s₂ := S2) (f := g)
      omega
    calc
      ∑ A ∈ Cuts, g A ≤ ∑ A ∈ (C1 ∪ C2) ∪ Cmid, g A := sum_le_sum_of_subset hsub
      _ ≤ (∑ A ∈ C1 ∪ C2, g A) + ∑ A ∈ Cmid, g A := hsum_union _ _
      _ ≤ _ := Nat.add_le_add_right (hsum_union _ _) _
  have hC1_le : 16 * ∑ A ∈ C1, g A ≤ 3 * 2 ^ m := by
    have hC1_card : C1.card ≤ n := by
      have hs : C1 ⊆ (univ : Finset (Fin n)).image (fun x => {x}) := by
        intro A hA
        obtain ⟨x, hx⟩ := card_eq_one.mp (mem_filter.mp hA).2
        exact mem_image.mpr ⟨x, mem_univ x, hx.symm⟩
      exact (card_le_card hs).trans (card_image_le.trans (by simp))
    have hterm : ∀ A ∈ C1, g A = 2 ^ (m - d) := by
      intro A hA; dsimp only [g]; rw [(mem_filter.mp hA).2, one_mul, Nat.add_sub_cancel]
    have hdm : d ≤ m := by
      have hcs : ({⟨0, hn⟩} : Finset (Fin n)).card = 1 := card_singleton _
      have hA : ({⟨0, hn⟩} : Finset (Fin n)) ∈ Cuts :=
        mem_filter.mpr ⟨mem_univ _, by omega, by omega⟩
      have hce := (cutEdges_card_ge G {⟨0, hn⟩} hd_le (by omega)).trans (hcut_le_m _)
      rw [hcs, one_mul, Nat.add_sub_cancel] at hce
      exact hce
    rw [sum_congr rfl hterm, sum_const, smul_eq_mul]
    have hp := sixteen_mul_le_three_pow hn6 h2d
    calc
      16 * (C1.card * 2 ^ (m - d)) ≤ 16 * (n * 2 ^ (m - d)) :=
        Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right _ hC1_card)
      _ = (16 * n) * 2 ^ (m - d) := by ring
      _ ≤ (3 * 2 ^ d) * 2 ^ (m - d) := Nat.mul_le_mul_right _ hp
      _ = 3 * (2 ^ d * 2 ^ (m - d)) := by ring
      _ = 3 * 2 ^ m := by rw [← pow_add, Nat.add_sub_cancel' hdm]
  have hC2_le : 16 * ∑ A ∈ C2, g A ≤ 2 ^ m := by
    have hC2_card : C2.card ≤ n * (n - 1) / 2 := by
      have hs : C2 ⊆ (univ : Finset (Fin n)).powersetCard 2 := by
        intro A hA
        exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hA).2⟩
      exact (card_le_card hs).trans (by rw [card_powersetCard, card_univ, Fintype.card_fin, Nat.choose_two_right])
    have hterm : ∀ A ∈ C2, g A ≤ 2 ^ (m - (n + 2)) := by
      intro A hA; dsimp only [g]
      rw [(mem_filter.mp hA).2]
      exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (by omega : n + 2 ≤ 2 * (d + 1 - 2)) m)
    have hm_ge : n + 2 ≤ m := by
      have h01 : (⟨0, hn⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h => by
        have hv := congrArg Fin.val h
        dsimp only at hv
        omega
      have hcp : ({⟨0, hn⟩, ⟨1, by omega⟩} : Finset (Fin n)).card = 2 := card_pair h01
      have hA : ({⟨0, hn⟩, ⟨1, by omega⟩} : Finset (Fin n)) ∈ Cuts :=
        mem_filter.mpr ⟨mem_univ _, by rw [hcp]; omega, by rw [hcp]; omega⟩
      have hce := (cutEdges_card_ge G {⟨0, hn⟩, ⟨1, by omega⟩} hd_le (by rw [hcp]; omega)).trans (hcut_le_m _)
      rw [hcp] at hce
      omega
    have h2p := two_mul_n_pred_le_pow hn6
    have h16_c2 : 16 * C2.card ≤ 2 ^ (n + 2) := by
      have h8 : 2 * C2.card ≤ n * (n - 1) := by omega
      calc
        16 * C2.card = 8 * (2 * C2.card) := by ring
        _ ≤ 8 * (n * (n - 1)) := Nat.mul_le_mul_left 8 h8
        _ = 4 * (2 * n * (n - 1)) := by ring
        _ ≤ 4 * 2 ^ n := Nat.mul_le_mul_left 4 h2p
        _ = 2 ^ (n + 2) := by rw [pow_add]; ring
    calc
      16 * ∑ A ∈ C2, g A ≤ 16 * (C2.card * 2 ^ (m - (n + 2))) := by
        refine Nat.mul_le_mul_left 16 ?_
        calc ∑ A ∈ C2, g A ≤ ∑ _A ∈ C2, 2 ^ (m - (n + 2)) := sum_le_sum hterm
          _ = C2.card * 2 ^ (m - (n + 2)) := by rw [sum_const, smul_eq_mul]
      _ = (16 * C2.card) * 2 ^ (m - (n + 2)) := by ring
      _ ≤ 2 ^ (n + 2) * 2 ^ (m - (n + 2)) := Nat.mul_le_mul_right _ h16_c2
      _ = 2 ^ m := by rw [← pow_add, Nat.add_sub_cancel' hm_ge]
  have hCmid_le : 16 * ∑ A ∈ Cmid, g A ≤ 2 * 2 ^ m := by
    have hCmid_card : Cmid.card ≤ 2 ^ n := by
      have hs : Cmid ⊆ (univ : Finset (Fin n)).powerset := fun A _ => mem_powerset.mpr (subset_univ A)
      exact (card_le_card hs).trans (by simp)
    have hterm : ∀ A ∈ Cmid, g A ≤ 2 ^ (m - (3 * n) / 2) := by
      intro A hA; dsimp only [g]
      have hAc := (mem_filter.mp (mem_filter.mp hA).1).2
      have h3 := (mem_filter.mp hA).2
      have hprod_z : (3 * n : ℤ) ≤ 2 * ((A.card : ℤ) * ((d : ℤ) + 1 - A.card)) := by
        have hnonneg : (0 : ℤ) ≤ ((A.card : ℤ) - 3) * ((n : ℤ) - 2 * A.card) :=
          mul_nonneg (by omega) (by omega)
        have h2d_z : (n : ℤ) + 4 ≤ 2 * (d : ℤ) := by exact_mod_cast h2d
        have hstep : (A.card : ℤ) * ((n : ℤ) + 6 - 2 * A.card) ≤
            2 * ((A.card : ℤ) * ((d : ℤ) + 1 - A.card)) := by
          have : 0 ≤ (A.card : ℤ) * (2 * (d : ℤ) - (n : ℤ) - 4) :=
            mul_nonneg (by omega) (by omega)
          linarith
        linarith
      have hprod_nat : (3 * n) / 2 ≤ A.card * (d + 1 - A.card) := by
        have hAd : A.card ≤ d + 1 := by omega
        have h_z : ((A.card * (d + 1 - A.card) : ℕ) : ℤ) =
            (A.card : ℤ) * ((d : ℤ) + 1 - A.card) := by
          zify [hAd]
        omega
      exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hprod_nat m)
    have hm_ge : (3 * n) / 2 ≤ m := by
      let B : Finset (Fin n) := univ.filter (fun x : Fin n => x.val < n / 2)
      have hB_card : B.card = n / 2 := by
        rw [← Fintype.card_fin (n / 2), ← card_univ]
        symm
        refine Finset.card_bij (fun (i : Fin (n / 2)) _ => (⟨i.1, by omega⟩ : Fin n)) ?_ ?_ ?_
        · intro i _; exact mem_filter.mpr ⟨mem_univ _, i.2⟩
        · intro i j _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro x hx
          exact ⟨⟨x.val, (mem_filter.mp hx).2⟩, mem_univ _, Fin.ext rfl⟩
      have hB_mem : B ∈ Cuts := mem_filter.mpr ⟨mem_univ _, by omega, by omega⟩
      have hce := (cutEdges_card_ge G B hd_le (by omega)).trans (hcut_le_m _)
      have hB_ge : (3 * n) / 2 ≤ B.card * (d + 1 - B.card) := by
        rw [hB_card]
        have h3n2 : 3 ≤ n / 2 := by omega
        have hprod_z : (3 * n : ℤ) ≤ 2 * (((n / 2 : ℕ) : ℤ) * ((d : ℤ) + 1 - (n / 2 : ℕ))) := by
          have hnonneg : (0 : ℤ) ≤ (((n / 2 : ℕ) : ℤ) - 3) * ((n : ℤ) - 2 * ((n / 2 : ℕ) : ℤ)) :=
            mul_nonneg (by omega) (by omega)
          have h2d_z : (n : ℤ) + 4 ≤ 2 * (d : ℤ) := by exact_mod_cast h2d
          have hstep : ((n / 2 : ℕ) : ℤ) * ((n : ℤ) + 6 - 2 * ((n / 2 : ℕ) : ℤ)) ≤
              2 * (((n / 2 : ℕ) : ℤ) * ((d : ℤ) + 1 - ((n / 2 : ℕ) : ℤ))) := by
            have : 0 ≤ ((n / 2 : ℕ) : ℤ) * (2 * (d : ℤ) - (n : ℤ) - 4) :=
              mul_nonneg (by omega) (by omega)
            linarith
          linarith
        have hle_b : n / 2 ≤ d + 1 := by omega
        have h_z : ((n / 2 * (d + 1 - n / 2) : ℕ) : ℤ) =
            ((n / 2 : ℕ) : ℤ) * ((d : ℤ) + 1 - (n / 2 : ℕ)) := by
          zify [hle_b]
        omega
      exact hB_ge.trans hce
    have h16m := sixteen_pow_le_two_pow_mid hn6
    calc
      16 * ∑ A ∈ Cmid, g A ≤ 16 * (Cmid.card * 2 ^ (m - (3 * n) / 2)) := by
        refine Nat.mul_le_mul_left 16 ?_
        calc ∑ A ∈ Cmid, g A ≤ ∑ _A ∈ Cmid, 2 ^ (m - (3 * n) / 2) := sum_le_sum hterm
          _ = Cmid.card * 2 ^ (m - (3 * n) / 2) := by rw [sum_const, smul_eq_mul]
      _ ≤ 16 * (2 ^ n * 2 ^ (m - (3 * n) / 2)) :=
        Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right _ hCmid_card)
      _ = (16 * 2 ^ n) * 2 ^ (m - (3 * n) / 2) := by ring
      _ ≤ (2 * 2 ^ ((3 * n) / 2)) * 2 ^ (m - (3 * n) / 2) := Nat.mul_le_mul_right _ h16m
      _ = 2 * (2 ^ ((3 * n) / 2) * 2 ^ (m - (3 * n) / 2)) := by ring
      _ = 2 * 2 ^ m := by rw [← pow_add, Nat.add_sub_cancel' hm_ge]
  have h16_disconn : 16 * Disconn.ncard ≤ 6 * 2 ^ m := by
    calc
      16 * Disconn.ncard ≤ 16 * ∑ A ∈ Cuts, g A := Nat.mul_le_mul_left 16 hsum_bound
      _ ≤ 16 * ((∑ A ∈ C1, g A) + (∑ A ∈ C2, g A) + ∑ A ∈ Cmid, g A) :=
        Nat.mul_le_mul_left 16 hsplit
      _ = 16 * ∑ A ∈ C1, g A + 16 * ∑ A ∈ C2, g A + 16 * ∑ A ∈ Cmid, g A := by ring
      _ ≤ 3 * 2 ^ m + 2 ^ m + 2 * 2 ^ m := Nat.add_le_add (Nat.add_le_add hC1_le hC2_le) hCmid_le
      _ = 6 * 2 ^ m := by ring
  have hconn_eq : Conn.ncard = connectingCount G := rfl
  dsimp only [m] at h16_disconn hpart
  omega

/-- Any graph on `Fin n` (`1 ≤ n`) with `∀ v, n + 4 ≤ 2 * G.degree v` has reliability
strictly above `1/2` and is not half-connected. -/
theorem min_deg_gt_half {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    (hdeg : ∀ v : Fin n, n + 4 ≤ 2 * G.degree v) :
    2 ^ G.edgeSet.ncard < 2 * connectingCount G ∧ ¬ IsHalfConnected G := by
  have h58 := min_deg_rel_ge_five_eighths hn G hdeg
  have hpos := Nat.two_pow_pos G.edgeSet.ncard
  have hgt : 2 ^ G.edgeSet.ncard < 2 * connectingCount G := by omega
  exact ⟨hgt, fun hc => by unfold IsHalfConnected at hc; omega⟩

/-- Every half-connected graph on `Fin n` has at least one vertex of degree `< (n + 4) / 2`. -/
theorem half_min_deg_lt {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsHalfConnected G) :
    ∃ v : Fin n, 2 * G.degree v < n + 4 := by
  have hn2 := half_connected_two_le_order hG
  by_contra hnot
  push Not at hnot
  exact (min_deg_gt_half (by omega) G hnot).2 hG

#print axioms min_deg_rel_ge_five_eighths
#print axioms min_deg_gt_half
#print axioms half_min_deg_lt
end OMA.S_half_connected_spanning_subgraphs.MinDegreeBound
