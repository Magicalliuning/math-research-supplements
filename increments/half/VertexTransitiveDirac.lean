import EdgeConnectivityBound
import Mathlib.Combinatorics.SimpleGraph.Maps

/-! Mader's edge-connectivity theorem for vertex-transitive graphs, the exact
double-logarithmic degree sandwich for vertex-transitive (e.g., Cayley and circulant)
half-connected graphs, and Ore/Dirac minimum-degree obstructions.

Main results:
* `cutEdges_submodular`: `(cutEdges G (A ∩ B)).ncard + (cutEdges G (A ∪ B)).ncard ≤
    (cutEdges G A).ncard + (cutEdges G B).ncard`.
* `vertexTransitive_edge_conn_eq_deg` (Mader's theorem): every connected vertex-transitive
  graph `G : SimpleGraph (Fin n)` (`2 ≤ n`) of regularity degree `d` is `d`-edge-connected
  (`IsEdgeConnected G d`).
* `vertexTransitive_high_deg_not_half` and `half_vertexTransitive_deg_sandwich`: every
  vertex-transitive half-connected graph of order `n ≥ 2` and regularity degree `d`
  satisfies both `n < (d + 1) * 2 ^ d` (lower bound `d = Ω(log n)`) and
  `2 ^ (d + 1) ≤ (d + 2) * n ^ 2` (upper bound `d ≤ 2 log₂ n + log₂ log₂ n + 1`).
* `ore_diam_two` and `half_ore_min_deg_bound`: every graph satisfying Ore's condition
  (`∀ u v, u ≠ v → ¬ G.Adj u v → n ≤ G.degree u + G.degree v`) has diameter `≤ 2`, hence
  `λ(G) = δ(G)`, so every half-connected Ore graph has a vertex `v` with
  `2 ^ (G.degree v + 1) ≤ (G.degree v + 2) * n ^ 2`.
* `dirac_gt_half_of_order_ge_23` and `half_dirac_order_le_22`: every Dirac graph
  (`∀ v, n ≤ 2 * G.degree v`) of order `n ≥ 23` has reliability strictly above `1/2`
  and is not half-connected; every half-connected Dirac graph has `n ≤ 22`.
* `regular_diam_two_sandwich` and `half_density_diam_two_order_le_25`: every `d`-regular
  diameter-`≤ 2` half-connected graph (including all connected strongly regular, Moore,
  and Paley graphs) satisfies `n < (d + 1) * 2 ^ d ∧ 2 ^ (d + 1) ≤ (d + 2) * n ^ 2`,
  and if `n ≤ 2 * d + 1` then `n ≤ 25`. -/
namespace OMA.S_half_connected_spanning_subgraphs.VertexTransitiveDirac
open SimpleGraph Finset Degenerate Structure EdgeConnectivity
open scoped Classical

/-! ### Part 1: Ordered-pair cut representation, symmetry, automorphism invariance, submodularity -/

/-- The finite set of ordered crossing edges from `A` to `Aᶜ`. -/
private noncomputable def dirCut {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    Finset (Fin n × Fin n) :=
  (A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)

private lemma cutEdges_ncard_eq_dirCut_card {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    (cutEdges G A).ncard = (dirCut G A).card := by
  rw [← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    have hmf := mem_filter.mp (Finset.mem_coe.mp hp)
    obtain ⟨h1, h2⟩ := mem_product.mp hmf.1
    exact ⟨(mem_edgeSet _).mpr hmf.2, ⟨p.1, h1, Sym2.mem_mk_left _ _⟩,
      ⟨p.2, h2, Sym2.mem_mk_right _ _⟩⟩
  · intro p₁ p₂ hp₁ hp₂ heq
    have h1 := mem_product.mp (mem_filter.mp (Finset.mem_coe.mp hp₁)).1
    have h2 := mem_product.mp (mem_filter.mp (Finset.mem_coe.mp hp₂)).1
    rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨_, hb⟩
    · exact Prod.ext ha hb
    · exact ((mem_compl.mp h1.2) (hb ▸ h2.1)).elim
  · intro e he
    obtain ⟨heG, ⟨a, haA, hae⟩, ⟨b, hbAc, hbe⟩⟩ := he
    have hab : a ≠ b := fun h => (mem_compl.mp hbAc) (h ▸ haA)
    have he_eq : e = s(a, b) := by
      induction e using Sym2.inductionOn with
      | _ x y =>
        rcases Sym2.mem_iff.mp hae with rfl | rfl
        · rcases Sym2.mem_iff.mp hbe with h1 | rfl
          · exact (hab h1.symm).elim
          · rfl
        · rcases Sym2.mem_iff.mp hbe with rfl | h2
          · exact Sym2.eq_swap
          · exact (hab h2.symm).elim
    have hadj : G.Adj a b := (mem_edgeSet _).mp (he_eq ▸ heG)
    exact ⟨(a, b), Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨haA, hbAc⟩, hadj⟩), he_eq.symm⟩

private lemma dirCut_compl {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    (dirCut G Aᶜ).card = (dirCut G A).card := by
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    have hmf := mem_filter.mp hp
    obtain ⟨h1, h2⟩ := mem_product.mp hmf.1
    rw [compl_compl] at h2
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hmf.2.symm⟩
  · intro p₁ _ p₂ _ heq
    exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
  · intro p hp
    have hmf := mem_filter.mp hp
    obtain ⟨h1, h2⟩ := mem_product.mp hmf.1
    refine ⟨(p.2, p.1), mem_filter.mpr ⟨mem_product.mpr ⟨h2, by rwa [compl_compl]⟩, hmf.2.symm⟩, rfl⟩

private lemma cutEdges_ncard_compl {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    (cutEdges G Aᶜ).ncard = (cutEdges G A).ncard := by
  rw [cutEdges_ncard_eq_dirCut_card, cutEdges_ncard_eq_dirCut_card, dirCut_compl]

private lemma dirCut_card_eq_sum_indicator {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    (dirCut G A).card =
      ∑ p : Fin n × Fin n, if G.Adj p.1 p.2 ∧ p.1 ∈ A ∧ p.2 ∉ A then 1 else 0 := by
  rw [Finset.sum_boole, Nat.cast_id]
  congr 1
  ext ⟨u, v⟩
  simp only [dirCut, mem_filter, mem_product, mem_compl, mem_univ, true_and]
  tauto

/-- Submodularity of the edge-cut function on `Finset (Fin n)`. -/
theorem cutEdges_submodular {n : ℕ} (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :
    (cutEdges G (A ∩ B)).ncard + (cutEdges G (A ∪ B)).ncard ≤
      (cutEdges G A).ncard + (cutEdges G B).ncard := by
  simp only [cutEdges_ncard_eq_dirCut_card, dirCut_card_eq_sum_indicator, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun ⟨u, v⟩ _ => ?_)
  by_cases huv : G.Adj u v
  · by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A <;>
      by_cases huB : u ∈ B <;> by_cases hvB : v ∈ B <;>
      simp [huv, huA, hvA, huB, hvB]
  · simp [huv]

private lemma cutEdges_ncard_map_iso {n : ℕ} {G : SimpleGraph (Fin n)} (φ : G ≃g G)
    (A : Finset (Fin n)) :
    (cutEdges G (A.map φ.toEquiv.toEmbedding)).ncard = (cutEdges G A).ncard := by
  rw [cutEdges_ncard_eq_dirCut_card, cutEdges_ncard_eq_dirCut_card]
  symm
  refine Finset.card_bij (fun p _ => (φ p.1, φ p.2)) ?_ ?_ ?_
  · intro p hp
    have hmf := mem_filter.mp hp
    obtain ⟨h1, h2⟩ := mem_product.mp hmf.1
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_map.mpr ⟨p.1, h1, rfl⟩, ?_⟩, φ.map_rel_iff.mpr hmf.2⟩
    rw [mem_compl, mem_map]
    rintro ⟨x, hxA, hxe⟩
    have hx : x = p.2 := φ.injective hxe
    exact (mem_compl.mp h2) (hx ▸ hxA)
  · intro p₁ _ p₂ _ heq
    exact Prod.ext (φ.injective (congrArg Prod.fst heq)) (φ.injective (congrArg Prod.snd heq))
  · intro q hq
    have hmf := mem_filter.mp hq
    obtain ⟨h1, h2⟩ := mem_product.mp hmf.1
    obtain ⟨u, huA, huq⟩ := mem_map.mp h1
    let v := φ.symm q.2
    have hvq : φ v = q.2 := φ.apply_symm_apply q.2
    have hvAc : v ∈ Aᶜ := by
      rw [mem_compl]
      intro hvA
      exact (mem_compl.mp h2) (mem_map.mpr ⟨v, hvA, hvq⟩)
    have huq' : φ u = q.1 := huq
    have huv : G.Adj u v := φ.map_rel_iff.mp (by rw [huq', hvq]; exact hmf.2)
    exact ⟨(u, v), mem_filter.mpr ⟨mem_product.mpr ⟨huA, hvAc⟩, huv⟩, Prod.ext huq' hvq⟩

private lemma dirCut_card_eq_sum_outdeg {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    (dirCut G A).card = ∑ u ∈ A, (Aᶜ.filter (G.Adj u)).card := by
  unfold dirCut
  rw [Finset.card_filter, Finset.sum_product]
  refine sum_congr rfl (fun u _ => ?_)
  rw [Finset.card_filter]

private lemma cutEdges_pos_of_connected {n : ℕ} {G : SimpleGraph (Fin n)} (hc : G.Connected)
    {A : Finset (Fin n)} (hAne : A.Nonempty) (hAnu : A ≠ univ) :
    0 < (cutEdges G A).ncard := by
  have hAcne : Aᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h; apply hAnu; rw [← compl_compl A, h, compl_empty]
  obtain ⟨u, huA⟩ := hAne
  obtain ⟨v, hvAc⟩ := hAcne
  obtain ⟨w⟩ := hc u v
  have hex : ∀ {x y : Fin n} (p : G.Walk x y), x ∈ A → y ∈ Aᶜ →
      ∃ a ∈ A, ∃ b ∈ Aᶜ, G.Adj a b := by
    intro x y p
    induction p with
    | nil => intro hx hy; exact ((mem_compl.mp hy) hx).elim
    | @cons x z y hxz p' ih =>
      intro hx hy
      by_cases hz : z ∈ A
      · exact ih hz hy
      · exact ⟨x, hx, z, mem_compl.mpr hz, hxz⟩
  obtain ⟨a, haA, b, hbAc, hab⟩ := hex w huA hvAc
  rw [cutEdges_ncard_eq_dirCut_card]
  exact card_pos.mpr ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨haA, hbAc⟩, hab⟩⟩

/-! ### Part 2: Vertex-transitive graphs and Mader's theorem (`λ(G) = d`) -/

/-- A graph `G` on `Fin n` is vertex-transitive if its automorphism group acts transitively
on `Fin n`. -/
def IsVertexTransitive {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ u v : Fin n, ∃ φ : G ≃g G, φ u = v

lemma vertexTransitive_regular {n : ℕ} {G : SimpleGraph (Fin n)} (hvt : IsVertexTransitive G) :
    ∀ u v : Fin n, G.degree u = G.degree v := by
  intro u v
  obtain ⟨φ, rfl⟩ := hvt u v
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => φ w) ?_ ?_ ?_
  · intro w hw
    exact (mem_neighborFinset _ _ _).mpr (φ.map_rel_iff.mpr ((mem_neighborFinset _ _ _).mp hw))
  · intro w₁ _ w₂ _ h
    exact φ.injective h
  · intro w hw
    refine ⟨φ.symm w, (mem_neighborFinset _ _ _).mpr ?_, φ.apply_symm_apply w⟩
    exact φ.map_rel_iff.mp (by rw [φ.apply_symm_apply]; exact (mem_neighborFinset _ _ _).mp hw)

/-- Mader's theorem (1971): every connected vertex-transitive graph of regularity degree `d`
is `d`-edge-connected (`λ(G) = d`). -/
theorem vertexTransitive_edge_conn_eq_deg {n d : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 2 ≤ n) (hc : G.Connected) (hvt : IsVertexTransitive G)
    (hdeg : ∀ v : Fin n, G.degree v = d) :
    IsEdgeConnected G d := by
  by_contra hnot
  unfold IsEdgeConnected at hnot
  push Not at hnot
  obtain ⟨A₀, hA₀ne, hA₀nu, hA₀lt⟩ := hnot
  -- Half-size nontrivial cuts: nonempty sets of cardinality `≤ n / 2`.
  let HalfCuts : Finset (Finset (Fin n)) :=
    univ.filter (fun X : Finset (Fin n) => X.Nonempty ∧ X.card ≤ n / 2)
  have hHC_ne : HalfCuts.Nonempty := by
    refine ⟨{⟨0, by omega⟩}, mem_filter.mpr ⟨mem_univ _, singleton_nonempty _, ?_⟩⟩
    simp only [card_singleton]
    omega
  -- Minimum cut size `lam` among all half-size nontrivial cuts.
  let lam := (HalfCuts.image (fun X => (cutEdges G X).ncard)).min' (hHC_ne.image _)
  have hlam_le : ∀ X ∈ HalfCuts, lam ≤ (cutEdges G X).ncard := fun X hX =>
    Finset.min'_le _ _ (mem_image_of_mem _ hX)
  have hlam_lt_d : lam < d := by
    by_cases hle : A₀.card ≤ n / 2
    · exact lt_of_le_of_lt (hlam_le A₀ (mem_filter.mpr ⟨mem_univ _, hA₀ne, hle⟩)) hA₀lt
    · have hAc_ne : A₀ᶜ.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h; apply hA₀nu; rw [← compl_compl A₀, h, compl_empty]
      have hAc_le : A₀ᶜ.card ≤ n / 2 := by
        have := Finset.card_add_card_compl A₀
        rw [Fintype.card_fin] at this
        omega
      have hle' := hlam_le A₀ᶜ (mem_filter.mpr ⟨mem_univ _, hAc_ne, hAc_le⟩)
      rw [cutEdges_ncard_compl] at hle'
      exact lt_of_le_of_lt hle' hA₀lt
  -- Atoms: minimum-cut half-size sets of minimum cardinality.
  let MinCuts := HalfCuts.filter (fun X => (cutEdges G X).ncard = lam)
  have hMC_ne : MinCuts.Nonempty := by
    have hmem := Finset.min'_mem (HalfCuts.image (fun X => (cutEdges G X).ncard)) (hHC_ne.image _)
    obtain ⟨X, hX, hXeq⟩ := mem_image.mp hmem
    exact ⟨X, mem_filter.mpr ⟨hX, hXeq⟩⟩
  let a := (MinCuts.image Finset.card).min' (hMC_ne.image _)
  have ha_mem := Finset.min'_mem (MinCuts.image Finset.card) (hMC_ne.image _)
  obtain ⟨A, hA_MC, hA_card⟩ := mem_image.mp ha_mem
  have hA_HC := (mem_filter.mp hA_MC).1
  have hA_cut : (cutEdges G A).ncard = lam := (mem_filter.mp hA_MC).2
  have hA_ne : A.Nonempty := (mem_filter.mp hA_HC).2.1
  have hA_le : A.card ≤ n / 2 := (mem_filter.mp hA_HC).2.2
  have hA_nu : A ≠ univ := by
    intro h; rw [h, card_univ, Fintype.card_fin] at hA_le; omega
  have hA_min_card : ∀ X ∈ MinCuts, A.card ≤ X.card := by
    intro X hX
    rw [hA_card]
    exact Finset.min'_le _ _ (mem_image_of_mem _ hX)
  -- Key atom property: any automorphism image `B = φ(A)` is either equal to `A` or disjoint from `A`.
  have hatom : ∀ φ : G ≃g G, A.map φ.toEquiv.toEmbedding = A ∨
      Disjoint A (A.map φ.toEquiv.toEmbedding) := by
    intro φ
    set B := A.map φ.toEquiv.toEmbedding
    by_cases hdisj : Disjoint A B
    · exact Or.inr hdisj
    · left
      by_contra hne
      have hAB_ne : (A ∩ B).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hdisj
      have hB_card : B.card = A.card := Finset.card_map _
      have hB_cut : (cutEdges G B).ncard = lam := by
        rw [cutEdges_ncard_map_iso φ A, hA_cut]
      have hAB_lt : (A ∩ B).card < A.card := by
        have hle : (A ∩ B).card ≤ A.card := card_le_card inter_subset_left
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hlt
        · exfalso
          have hsub1 : A ⊆ B := by
            have := Finset.eq_of_subset_of_card_le inter_subset_left heq.ge
            exact this ▸ inter_subset_right
          have hBA : B = A := (Finset.eq_of_subset_of_card_le hsub1 hB_card.le).symm
          exact hne hBA
      have hAB_HC : A ∩ B ∈ HalfCuts :=
        mem_filter.mpr ⟨mem_univ _, hAB_ne, by omega⟩
      have hAB_ge : lam ≤ (cutEdges G (A ∩ B)).ncard := hlam_le _ hAB_HC
      -- `A ∪ B` is also a nontrivial cut (strictly smaller than `univ`).
      have hAuB_lt_n : (A ∪ B).card < n := by
        have h1 := Finset.card_union_add_card_inter A B
        have h2 : 1 ≤ (A ∩ B).card := card_pos.mpr hAB_ne
        omega
      have hAuB_ge : lam ≤ (cutEdges G (A ∪ B)).ncard := by
        by_cases hule : (A ∪ B).card ≤ n / 2
        · exact hlam_le _ (mem_filter.mpr ⟨mem_univ _, hA_ne.mono subset_union_left, hule⟩)
        · have hcompl_ne : (A ∪ B)ᶜ.Nonempty := by
            have hsum := Finset.card_add_card_compl (A ∪ B)
            rw [Fintype.card_fin] at hsum
            exact card_pos.mp (by omega)
          have hcompl_le : (A ∪ B)ᶜ.card ≤ n / 2 := by
            have hsum := Finset.card_add_card_compl (A ∪ B)
            rw [Fintype.card_fin] at hsum
            omega
          rw [← cutEdges_ncard_compl]
          exact hlam_le _ (mem_filter.mpr ⟨mem_univ _, hcompl_ne, hcompl_le⟩)
      have hsub := cutEdges_submodular G A B
      rw [hA_cut, hB_cut] at hsub
      have hAB_eq : (cutEdges G (A ∩ B)).ncard = lam := by omega
      have hAB_MC : A ∩ B ∈ MinCuts := mem_filter.mpr ⟨hAB_HC, hAB_eq⟩
      have := hA_min_card (A ∩ B) hAB_MC
      omega
  -- Every vertex in `A` has the exact same out-degree `k_out` to `Aᶜ`.
  have ⟨u₀, hu₀A⟩ := hA_ne
  let k_out := (Aᶜ.filter (G.Adj u₀)).card
  have hout_eq : ∀ v ∈ A, (Aᶜ.filter (G.Adj v)).card = k_out := by
    intro v hvA
    obtain ⟨φ, hφu⟩ := hvt u₀ v
    have hfix : A.map φ.toEquiv.toEmbedding = A := by
      rcases hatom φ with heq | hdisj
      · exact heq
      · exfalso
        exact Finset.disjoint_left.mp hdisj hvA (mem_map.mpr ⟨u₀, hu₀A, hφu⟩)
    symm
    refine Finset.card_bij (fun w _ => φ w) ?_ ?_ ?_
    · intro w hw
      have hmf := mem_filter.mp hw
      refine mem_filter.mpr ⟨?_, ?_⟩
      · rw [mem_compl]
        intro hmem
        rw [← hfix] at hmem
        obtain ⟨x, hxA, hxw⟩ := mem_map.mp hmem
        exact (mem_compl.mp hmf.1) (φ.injective hxw ▸ hxA)
      · rw [← hφu]
        exact φ.map_rel_iff.mpr hmf.2
    · intro w₁ _ w₂ _ h
      exact φ.injective h
    · intro w hw
      have hmf := mem_filter.mp hw
      let x := φ.symm w
      have hxw : φ x = w := φ.apply_symm_apply w
      have hxAc : x ∈ Aᶜ := by
        rw [mem_compl]
        intro hxA
        have : w ∈ A := hfix ▸ mem_map.mpr ⟨x, hxA, hxw⟩
        exact (mem_compl.mp hmf.1) this
      have hxu : G.Adj u₀ x := φ.map_rel_iff.mp (by rw [hφu, hxw]; exact hmf.2)
      exact ⟨x, mem_filter.mpr ⟨hxAc, hxu⟩, hxw⟩
  -- Compute `lam = A.card * k_out` and compare with `d = deg_A(u₀) + k_out ≤ (A.card - 1) + k_out`.
  have hlam_eq : lam = A.card * k_out := by
    rw [← hA_cut, cutEdges_ncard_eq_dirCut_card, dirCut_card_eq_sum_outdeg,
      sum_congr rfl hout_eq, sum_const, smul_eq_mul]
  have hlam_pos : 0 < lam := hA_cut ▸ cutEdges_pos_of_connected hc hA_ne hA_nu
  have hk_pos : 1 ≤ k_out := by
    by_contra hk0
    have : k_out = 0 := by omega
    rw [this, mul_zero] at hlam_eq
    omega
  have ha_pos : 1 ≤ A.card := card_pos.mpr hA_ne
  have hdeg_split : d = (A.filter (G.Adj u₀)).card + k_out := by
    rw [← hdeg u₀, ← card_neighborFinset_eq_degree]
    have hdisj : Disjoint (A.filter (G.Adj u₀)) (Aᶜ.filter (G.Adj u₀)) :=
      Finset.disjoint_filter_filter disjoint_compl_right
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext w
    simp only [mem_neighborFinset, mem_union, mem_filter, mem_compl]
    by_cases hw : w ∈ A <;> simp [hw]
  have hin_le : (A.filter (G.Adj u₀)).card ≤ A.card - 1 := by
    have hsub : A.filter (G.Adj u₀) ⊆ A.erase u₀ := by
      intro w hw
      have hmf := mem_filter.mp hw
      exact mem_erase.mpr ⟨hmf.2.ne.symm, hmf.1⟩
    calc
      (A.filter (G.Adj u₀)).card ≤ (A.erase u₀).card := card_le_card hsub
      _ = A.card - 1 := card_erase_of_mem hu₀A
  -- Since `1 ≤ A.card` and `1 ≤ k_out`, `(A.card - 1) + k_out ≤ A.card * k_out = lam`.
  have hprod_ge : (A.card - 1) + k_out ≤ A.card * k_out := by
    have : (A.card - 1) * (k_out - 1) + ((A.card - 1) + k_out) = A.card * k_out := by
      zify [ha_pos, hk_pos]; ring
    omega
  omega

/-- Every connected vertex-transitive graph `G` of order `n ≥ 2` and regularity degree `d`
with `(d + 2) * n ^ 2 < 2 ^ (d + 1)` has reliability strictly above `1/2` and is not
half-connected. -/
theorem vertexTransitive_high_deg_not_half {n d : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 2 ≤ n) (hc : G.Connected) (hvt : IsVertexTransitive G)
    (hdeg : ∀ v : Fin n, G.degree v = d)
    (hpow : (d + 2) * n ^ 2 < 2 ^ (d + 1)) :
    2 ^ G.edgeSet.ncard < 2 * connectingCount G ∧ ¬ IsHalfConnected G :=
  edge_conn_gt_half hn (vertexTransitive_edge_conn_eq_deg hn hc hvt hdeg) hpow

/-- Double-logarithmic degree sandwich for every vertex-transitive half-connected graph:
for every `n ≥ 2`, `IsVertexTransitive G`, `IsHalfConnected G`, and any vertex `v`,
its regularity degree `d = G.degree v` satisfies both
`n < (d + 1) * 2 ^ d` and `2 ^ (d + 1) ≤ (d + 2) * n ^ 2`. -/
theorem half_vertexTransitive_deg_sandwich {n : ℕ} {G : SimpleGraph (Fin n)}
    (hvt : IsVertexTransitive G) (hhalf : IsHalfConnected G) (v : Fin n) :
    n < (G.degree v + 1) * 2 ^ G.degree v ∧
      2 ^ (G.degree v + 1) ≤ (G.degree v + 2) * n ^ 2 := by
  have hn2 : 2 ≤ n := half_connected_two_le_order hhalf
  have hc : G.Connected := by
    have hpos : 0 < connectingCount G := by
      have h2 := Nat.two_pow_pos G.edgeSet.ncard
      unfold IsHalfConnected at hhalf; omega
    obtain ⟨H, hHG, hHconn⟩ := Set.nonempty_of_ncard_ne_zero (by omega : connectingCount G ≠ 0)
    exact hHconn.mono hHG
  have hdeg : ∀ u : Fin n, G.degree u = G.degree v := fun u => vertexTransitive_regular hvt u v
  refine ⟨max_degree_order_bound (fun u => (hdeg u).le) hhalf, ?_⟩
  by_contra hlt
  push Not at hlt
  exact (vertexTransitive_high_deg_not_half hn2 hc hvt hdeg hlt).2 hhalf

/-! ### Part 3: Ore's condition, Dirac's condition (`n ≥ 23`), and regular diameter-2 graphs -/

/-- Ore's condition (`deg u + deg v ≥ n` for all non-adjacent `u ≠ v`) forces diameter `≤ 2`. -/
theorem ore_diam_two {n : ℕ} {G : SimpleGraph (Fin n)}
    (hore : ∀ u v : Fin n, u ≠ v → ¬ G.Adj u v → n ≤ G.degree u + G.degree v) :
    ∀ u v : Fin n, u ≠ v → G.Adj u v ∨ ∃ w : Fin n, G.Adj u w ∧ G.Adj w v := by
  intro u v huv
  by_cases hadj : G.Adj u v
  · exact Or.inl hadj
  · right
    have hsum := hore u v huv hadj
    let Nu := G.neighborFinset u
    let Nv := G.neighborFinset v
    have hsub : Nu ∪ Nv ⊆ (univ.erase u).erase v := by
      intro w hw
      rcases mem_union.mp hw with hwu | hwv
      · have h1 := (mem_neighborFinset _ _ _).mp hwu
        refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨h1.ne.symm, mem_univ _⟩⟩
        intro heq; subst heq; exact hadj h1
      · have h2 := (mem_neighborFinset _ _ _).mp hwv
        refine mem_erase.mpr ⟨h2.ne.symm, mem_erase.mpr ⟨?_, mem_univ _⟩⟩
        intro heq; subst heq; exact hadj h2.symm
    have hcard_rhs : ((univ.erase u).erase v).card = n - 2 := by
      have hv_mem : v ∈ (univ : Finset (Fin n)).erase u := mem_erase.mpr ⟨huv.symm, mem_univ _⟩
      rw [card_erase_of_mem hv_mem, card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin]
      omega
    have hunion_le : (Nu ∪ Nv).card ≤ n - 2 := hcard_rhs ▸ card_le_card hsub
    have hci := Finset.card_union_add_card_inter Nu Nv
    rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hci
    have hinter_pos : 0 < (Nu ∩ Nv).card := by omega
    obtain ⟨w, hw⟩ := card_pos.mp hinter_pos
    obtain ⟨hwu, hwv⟩ := mem_inter.mp hw
    exact ⟨w, (mem_neighborFinset _ _ _).mp hwu, ((mem_neighborFinset _ _ _).mp hwv).symm⟩

/-- Every half-connected graph satisfying Ore's condition has a vertex whose degree obeys
the logarithmic bound `2 ^ (G.degree v + 1) ≤ (G.degree v + 2) * n ^ 2`. -/
theorem half_ore_min_deg_bound {n : ℕ} {G : SimpleGraph (Fin n)}
    (hore : ∀ u v : Fin n, u ≠ v → ¬ G.Adj u v → n ≤ G.degree u + G.degree v)
    (hhalf : IsHalfConnected G) :
    ∃ v : Fin n, 2 ^ (G.degree v + 1) ≤ (G.degree v + 2) * n ^ 2 :=
  half_diam_two_min_deg_bound (ore_diam_two hore) hhalf

private lemma dirac_threshold_ineq {n : ℕ} (hn : 23 ≤ n) :
    ((n + 1) / 2 + 2) * n ^ 2 < 2 ^ ((n + 1) / 2 + 1) := by
  have hgen : ∀ k : ℕ, 12 ≤ k → (k + 2) * (2 * k) ^ 2 < 2 ^ (k + 1) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h12 : k < 12
      · have hk12 : k + 1 = 12 := by omega
        rw [hk12]; norm_num
      · have ih' := ih (by omega)
        rw [pow_succ' 2 (k + 1)]
        have hgrow : (k + 1 + 2) * (2 * (k + 1)) ^ 2 ≤ 2 * ((k + 2) * (2 * k) ^ 2) := by
          have h1 : (2 * (k + 1)) ^ 2 = 4 * k ^ 2 + 8 * k + 4 := by ring
          have h2 : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
          rw [h1, h2]
          have : 0 ≤ 4 * k ^ 3 - 4 * k ^ 2 - 20 * k - 12 := by nlinarith
          nlinarith
        omega
  have hk_ge : 12 ≤ (n + 1) / 2 := by omega
  have hn_le : n ≤ 2 * ((n + 1) / 2) := by omega
  have hsq : n ^ 2 ≤ (2 * ((n + 1) / 2)) ^ 2 := Nat.pow_le_pow_left hn_le 2
  calc
    ((n + 1) / 2 + 2) * n ^ 2 ≤ ((n + 1) / 2 + 2) * (2 * ((n + 1) / 2)) ^ 2 :=
      Nat.mul_le_mul_left _ hsq
    _ < 2 ^ ((n + 1) / 2 + 1) := hgen _ hk_ge

/-- Every Dirac graph (`∀ v, n ≤ 2 * G.degree v`, i.e., `δ(G) ≥ ⌈n / 2⌉`) of order `n ≥ 23`
has reliability strictly above `1/2` and is not half-connected. -/
theorem dirac_gt_half_of_order_ge_23 {n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 23 ≤ n) (hdirac : ∀ v : Fin n, n ≤ 2 * G.degree v) :
    2 ^ G.edgeSet.ncard < 2 * connectingCount G ∧ ¬ IsHalfConnected G := by
  have hore : ∀ u v : Fin n, u ≠ v → ¬ G.Adj u v → n ≤ G.degree u + G.degree v := fun u v _ _ => by
    have hu := hdirac u; have hv := hdirac v; omega
  have hdeg : ∀ v : Fin n, (n + 1) / 2 ≤ G.degree v := fun v => by
    have hv := hdirac v; omega
  have hec : IsEdgeConnected G ((n + 1) / 2) :=
    diam_two_edge_conn_eq_min_deg (ore_diam_two hore) hdeg
  exact edge_conn_gt_half (by omega) hec (dirac_threshold_ineq hn)

/-- Every half-connected Dirac graph (`∀ v, n ≤ 2 * G.degree v`) has order at most `22`. -/
theorem half_dirac_order_le_22 {n : ℕ} {G : SimpleGraph (Fin n)}
    (hdirac : ∀ v : Fin n, n ≤ 2 * G.degree v) (hhalf : IsHalfConnected G) :
    n ≤ 22 := by
  by_contra hgt
  exact (dirac_gt_half_of_order_ge_23 (by omega) hdirac).2 hhalf

/-- Every `d`-regular diameter-`≤ 2` half-connected graph (including all connected strongly
regular, Moore, and Paley graphs) obeys the double-logarithmic degree sandwich
`n < (d + 1) * 2 ^ d` and `2 ^ (d + 1) ≤ (d + 2) * n ^ 2`. -/
theorem regular_diam_two_sandwich {n d : ℕ} {G : SimpleGraph (Fin n)}
    (hdiam : ∀ u v : Fin n, u ≠ v → G.Adj u v ∨ ∃ w : Fin n, G.Adj u w ∧ G.Adj w v)
    (hreg : ∀ v : Fin n, G.degree v = d) (hhalf : IsHalfConnected G) :
    n < (d + 1) * 2 ^ d ∧ 2 ^ (d + 1) ≤ (d + 2) * n ^ 2 := by
  refine ⟨max_degree_order_bound (fun v => (hreg v).le) hhalf, ?_⟩
  obtain ⟨v, hv⟩ := half_diam_two_min_deg_bound hdiam hhalf
  rwa [hreg v] at hv

/-- Every half-connected diameter-`≤ 2` graph with `∀ v, n ≤ 2 * G.degree v + 1` (covering
all Paley and conference graphs `d = (n - 1) / 2`) has order `n ≤ 25`. -/
theorem half_density_diam_two_order_le_25 {n : ℕ} {G : SimpleGraph (Fin n)}
    (hdiam : ∀ u v : Fin n, u ≠ v → G.Adj u v ∨ ∃ w : Fin n, G.Adj u w ∧ G.Adj w v)
    (hdeg : ∀ v : Fin n, n ≤ 2 * G.degree v + 1) (hhalf : IsHalfConnected G) :
    n ≤ 25 := by
  by_contra hgt
  have hn26 : 26 ≤ n := by omega
  have hd_ge : ∀ v : Fin n, n / 2 ≤ G.degree v := fun v => by have := hdeg v; omega
  have hec : IsEdgeConnected G (n / 2) := diam_two_edge_conn_eq_min_deg hdiam hd_ge
  have hgen : ∀ k : ℕ, 13 ≤ k → (k + 2) * (2 * k + 1) ^ 2 < 2 ^ (k + 1) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h13 : k < 13
      · have hk13 : k + 1 = 13 := by omega
        rw [hk13]; norm_num
      · have ih' := ih (by omega)
        rw [pow_succ' 2 (k + 1)]
        have hgrow : (k + 1 + 2) * (2 * (k + 1) + 1) ^ 2 ≤ 2 * ((k + 2) * (2 * k + 1) ^ 2) := by
          have : 0 ≤ 4 * k ^ 3 - 20 * k - 25 := by nlinarith
          nlinarith
        omega
  have hk13 : 13 ≤ n / 2 := by omega
  have hn_le : n ≤ 2 * (n / 2) + 1 := by omega
  have hpow : (n / 2 + 2) * n ^ 2 < 2 ^ (n / 2 + 1) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn_le 2)) (hgen _ hk13)
  exact (edge_conn_gt_half (by omega) hec hpow).2 hhalf

#print axioms cutEdges_submodular
#print axioms vertexTransitive_edge_conn_eq_deg
#print axioms vertexTransitive_high_deg_not_half
#print axioms half_vertexTransitive_deg_sandwich
#print axioms ore_diam_two
#print axioms half_ore_min_deg_bound
#print axioms dirac_gt_half_of_order_ge_23
#print axioms half_dirac_order_le_22
#print axioms regular_diam_two_sandwich
#print axioms half_density_diam_two_order_le_25

end OMA.S_half_connected_spanning_subgraphs.VertexTransitiveDirac
