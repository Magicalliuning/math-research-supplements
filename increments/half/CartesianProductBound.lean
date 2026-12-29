import VertexTransitiveDirac
import BipartiteApex

/-! Xu–Yang edge-connectivity lower bound for Cartesian products `G □ H`,
universal exclusion of bipartite Cartesian products and all hypercubes
`Q_d` (`d ≥ 2`), sharp finite order bound `a + b ≤ 17` for Rook's graphs
`K_a □ K_b`, and complete exclusion of high-alphabet Hamming graphs
`H(d, q)` (`q ≥ 9, d ≥ 2`).

Main results:
* `cartesianProd_degree`: `(G □ H).degree (u, v) = G.degree u + H.degree v`.
* `cartesianProd_bipartite` and `bipartite_cartesianProd_not_half`: the
  Cartesian product of any two bipartite graphs of orders `m, n ≥ 2` is
  bipartite and never half-connected.
* `hypercubeGraph_bipartite` and `hypercube_not_half`: every `d`-dimensional
  hypercube `Q_d` (`d ≥ 2`) is not half-connected.
* `cartesian_edge_conn_ge` (Xu–Yang 2006): if `G` (`m ≥ 2`) is `lamG`-edge-connected
  with minimum degree `≥ dG` and `H` (`n ≥ 2`) is `lamH`-edge-connected with
  minimum degree `≥ dH` (`lamG, lamH ≥ 1`), then `G □ H` is
  `min (min (lamG * n) (lamH * m)) (dG + dH)`-edge-connected.
* `half_cartesian_edge_conn_bound`: every half-connected Cartesian product
  `G □ H` satisfies `2 ^ (L + 1) ≤ (L + 2) * (m * n) ^ 2` where
  `L = min (min (lamG * n) (lamH * m)) (dG + dH)`.
* `rooksGraph_edge_conn`, `half_rooksGraph_bound`, and `half_rooksGraph_sum_le_17`:
  every half-connected Rook's graph `K_a □ K_b` (`a, b ≥ 2`) satisfies
  `2 ^ (a + b - 1) ≤ (a + b) * (a * b) ^ 2` and `a + b ≤ 17`.
* `hammingGraph_edge_conn`, `half_hammingGraph_bound`, and
  `hammingGraph_large_alphabet_not_half`: `H(d, q)` is `d * (q - 1)`-edge-connected,
  and for all `q ≥ 9` and `d ≥ 2`, `¬ IsHalfConnected (hammingGraph q d)`. -/
namespace OMA.S_half_connected_spanning_subgraphs.CartesianProduct
open SimpleGraph Finset Degenerate Structure EdgeConnectivity BipartiteApex
open scoped Classical

/-! ### Part 1: Cartesian product definition, degrees, bipartiteness, hypercubes -/

/-- Cartesian product `G □ H` on `Fin (m * n)` indexed via `finProdFinEquiv`. -/
def cartesianProd {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) :
    SimpleGraph (Fin (m * n)) where
  Adj x y :=
    let p := finProdFinEquiv.symm x
    let q := finProdFinEquiv.symm y
    (p.1 = q.1 ∧ H.Adj p.2 q.2) ∨ (p.2 = q.2 ∧ G.Adj p.1 q.1)
  symm := ⟨by
    intro x y h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨by
    intro x h
    rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact h2.ne rfl
    · exact h2.ne rfl⟩

lemma cartesianProd_adj_iff {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n))
    (u₁ u₂ : Fin m) (v₁ v₂ : Fin n) :
    (cartesianProd G H).Adj (finProdFinEquiv (u₁, v₁)) (finProdFinEquiv (u₂, v₂)) ↔
      (u₁ = u₂ ∧ H.Adj v₁ v₂) ∨ (v₁ = v₂ ∧ G.Adj u₁ u₂) := by
  simp only [cartesianProd, Equiv.symm_apply_apply]

theorem cartesianProd_degree {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n))
    (u : Fin m) (v : Fin n) :
    (cartesianProd G H).degree (finProdFinEquiv (u, v)) = G.degree u + H.degree v := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  let S₁ : Finset (Fin (m * n)) := (G.neighborFinset u).image (fun u' => finProdFinEquiv (u', v))
  let S₂ : Finset (Fin (m * n)) := (H.neighborFinset v).image (fun v' => finProdFinEquiv (u, v'))
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨u', hu', rfl⟩ := mem_image.mp hz1
    obtain ⟨v', hv', heq⟩ := mem_image.mp hz2
    have hpair := finProdFinEquiv.injective heq
    have hu'eq : u' = u := (Prod.mk.inj hpair).1.symm
    rw [hu'eq] at hu'
    exact ((mem_neighborFinset G u u).mp hu').ne rfl
  have hunion : (cartesianProd G H).neighborFinset (finProdFinEquiv (u, v)) = S₁ ∪ S₂ := by
    ext z
    obtain ⟨⟨u', v'⟩, rfl⟩ := finProdFinEquiv.surjective z
    rw [mem_neighborFinset, cartesianProd_adj_iff, mem_union, mem_image, mem_image]
    constructor
    · rintro (⟨rfl, hv'⟩ | ⟨rfl, hu'⟩)
      · exact Or.inr ⟨v', (mem_neighborFinset H v v').mpr hv', rfl⟩
      · exact Or.inl ⟨u', (mem_neighborFinset G u u').mpr hu', rfl⟩
    · rintro (⟨w, hw, heq⟩ | ⟨w, hw, heq⟩)
      · have hp := Prod.mk.inj (finProdFinEquiv.injective heq)
        rw [← hp.1, ← hp.2]
        exact Or.inr ⟨rfl, (mem_neighborFinset G u w).mp hw⟩
      · have hp := Prod.mk.inj (finProdFinEquiv.injective heq)
        rw [← hp.1, ← hp.2]
        exact Or.inl ⟨rfl, (mem_neighborFinset H v w).mp hw⟩
  have h1 : S₁.card = (G.neighborFinset u).card :=
    Finset.card_image_of_injective _ fun a b h => (Prod.mk.inj (finProdFinEquiv.injective h)).1
  have h2 : S₂.card = (H.neighborFinset v).card :=
    Finset.card_image_of_injective _ fun a b h => (Prod.mk.inj (finProdFinEquiv.injective h)).2
  rw [hunion, card_union_of_disjoint hdisj, h1, h2]

/-- The Cartesian product of two bipartite graphs is bipartite. -/
theorem cartesianProd_bipartite {m n : ℕ} {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
    (hG : IsBipartite G) (hH : IsBipartite H) : IsBipartite (cartesianProd G H) := by
  obtain ⟨cG, hcG⟩ := hG
  obtain ⟨cH, hcH⟩ := hH
  refine ⟨fun x => xor (cG (finProdFinEquiv.symm x).1) (cH (finProdFinEquiv.symm x).2), ?_⟩
  intro x y hxy
  dsimp only
  rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1]
    have hne : cH (finProdFinEquiv.symm x).2 ≠ cH (finProdFinEquiv.symm y).2 := hcH _ _ h2
    revert hne
    generalize cG (finProdFinEquiv.symm y).1 = a
    generalize cH (finProdFinEquiv.symm x).2 = b
    generalize cH (finProdFinEquiv.symm y).2 = c
    decide +revert
  · rw [h1]
    have hne : cG (finProdFinEquiv.symm x).1 ≠ cG (finProdFinEquiv.symm y).1 := hcG _ _ h2
    revert hne
    generalize cH (finProdFinEquiv.symm y).2 = a
    generalize cG (finProdFinEquiv.symm x).1 = b
    generalize cG (finProdFinEquiv.symm y).1 = c
    decide +revert

/-- No Cartesian product of two bipartite graphs of orders `m ≥ 2` and `n ≥ 2`
is half-connected. -/
theorem bipartite_cartesianProd_not_half {m n : ℕ} {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hG : IsBipartite G) (hH : IsBipartite H) :
    ¬ IsHalfConnected (cartesianProd G H) := by
  have hmn : 3 ≤ m * n := by nlinarith
  exact bipartite_not_half hmn (cartesianProd_bipartite hG hH)

/-- The `d`-dimensional hypercube `Q_d` on `Fin (2 ^ d)`, defined inductively
as `Q_0 = K_1` and `Q_{d+1} = Q_d □ K_2`. -/
def hypercubeGraph : (d : ℕ) → SimpleGraph (Fin (2 ^ d))
  | 0 => ⊥
  | d + 1 => cartesianProd (hypercubeGraph d) (⊤ : SimpleGraph (Fin 2))

theorem hypercubeGraph_bipartite (d : ℕ) : IsBipartite (hypercubeGraph d) := by
  induction d with
  | zero =>
    exact ⟨fun _ => false, fun _ _ h => False.elim h⟩
  | succ d ih =>
    have hK2 : IsBipartite (⊤ : SimpleGraph (Fin 2)) :=
      ⟨fun i => decide (i = 0), fun u v huv => by
        have hne : u ≠ v := huv
        fin_cases u <;> fin_cases v <;> simp_all⟩
    exact cartesianProd_bipartite ih hK2

/-- Every hypercube `Q_d` of dimension `d ≥ 2` is not half-connected. -/
theorem hypercube_not_half {d : ℕ} (hd : 2 ≤ d) :
    ¬ IsHalfConnected (hypercubeGraph d) := by
  have h3 : 3 ≤ 2 ^ d := by
    calc 3 ≤ 2 ^ 2 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
  exact bipartite_not_half h3 (hypercubeGraph_bipartite d)

/-! ### Part 2: Xu–Yang edge-connectivity lower bound for `G □ H` -/

private lemma cutEdges_compl_eq {k : ℕ} (F : SimpleGraph (Fin k)) (A : Finset (Fin k)) :
    cutEdges F Aᶜ = cutEdges F A := by
  ext e
  simp only [cutEdges, Set.mem_ofPred_eq, compl_compl]
  tauto

private lemma degree_inst_eq {k : ℕ} (F : SimpleGraph (Fin k)) (v : Fin k)
    (i₁ i₂ : Fintype (F.neighborSet v)) :
    @SimpleGraph.degree (Fin k) F v i₁ = @SimpleGraph.degree (Fin k) F v i₂ := by
  cases Subsingleton.elim i₁ i₂; rfl

/-- Every nonempty subset `B` of size `≤ d` in a graph of minimum degree `≥ d`
has at least `d` outgoing cut edges. -/
private lemma small_subset_cut_ge {k d : ℕ} {F : SimpleGraph (Fin k)}
    (hdeg : ∀ v : Fin k, d ≤ F.degree v)
    (B : Finset (Fin k)) (hB1 : 1 ≤ B.card) (hBd : B.card ≤ d) :
    d ≤ (cutEdges F B).ncard := by
  let dirC : Finset (Fin k × Fin k) := (B ×ˢ Bᶜ).filter (fun p => F.Adj p.1 p.2)
  have hdir_le : dirC.card ≤ (cutEdges F B).ncard := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn (fun p => s(p.1, p.2)) ?_ ?_ (Set.toFinite _)
    · intro p hp
      obtain ⟨hprod, hadj⟩ := mem_filter.mp (mem_coe.mp hp)
      obtain ⟨hp1, hp2⟩ := mem_product.mp hprod
      exact ⟨(mem_edgeSet F).mpr hadj, ⟨p.1, hp1, Sym2.mem_mk_left _ _⟩,
        ⟨p.2, hp2, Sym2.mem_mk_right _ _⟩⟩
    · intro p hp q hq heq
      obtain ⟨hp1, hp2⟩ := mem_product.mp (mem_filter.mp (mem_coe.mp hp)).1
      obtain ⟨hq1, hq2⟩ := mem_product.mp (mem_filter.mp (mem_coe.mp hq)).1
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exact (mem_compl.mp hp2 (h2 ▸ hq1)).elim
  have hdir_ge : B.card * (d + 1 - B.card) ≤ dirC.card := by
    have hsum : dirC.card = ∑ u ∈ B, (F.neighborFinset u ∩ Bᶜ).card := by
      have hbi : dirC = B.biUnion (fun u => (F.neighborFinset u ∩ Bᶜ).image (fun v => (u, v))) := by
        ext ⟨u, v⟩
        simp only [dirC, mem_filter, mem_product, mem_biUnion, mem_image, mem_inter,
          mem_neighborFinset, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hu, hv⟩, hadj⟩
          exact ⟨u, hu, v, ⟨hadj, hv⟩, rfl, rfl⟩
        · rintro ⟨u', hu', v', ⟨hadj, hv'⟩, rfl, rfl⟩
          exact ⟨⟨hu', hv'⟩, hadj⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun u _ => ?_
        exact Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
      · intro u₁ _ u₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨_, _, rfl⟩ := mem_image.mp hp1
        obtain ⟨_, _, h2⟩ := mem_image.mp hp2
        exact hne (Prod.mk.inj h2).1.symm
    rw [hsum]
    calc
      B.card * (d + 1 - B.card) = ∑ _u ∈ B, (d + 1 - B.card) := by simp
      _ ≤ ∑ u ∈ B, (F.neighborFinset u ∩ Bᶜ).card := Finset.sum_le_sum fun u hu => by
          have hsub : F.neighborFinset u ⊆ (B.erase u) ∪ (F.neighborFinset u ∩ Bᶜ) := by
            intro w hw
            by_cases hwB : w ∈ B
            · exact mem_union_left _ (mem_erase.mpr ⟨((mem_neighborFinset F u w).mp hw).ne.symm, hwB⟩)
            · exact mem_union_right _ (mem_inter.mpr ⟨hw, mem_compl.mpr hwB⟩)
          have hle := (card_le_card hsub).trans (card_union_le _ _)
          rw [card_neighborFinset_eq_degree, card_erase_of_mem hu] at hle
          have hd := hdeg u
          omega
  have hquad : d ≤ B.card * (d + 1 - B.card) := by
    zify [hB1, hBd, show B.card ≤ d + 1 by omega]
    nlinarith
  exact (hquad.trans hdir_ge).trans hdir_le

/-- Decomposing cut edges of `G □ H` into horizontal (`G`-fiber) and vertical
(`H`-fiber) cut edges. -/
private lemma cutEdges_cartesianProd_ge {m n : ℕ}
    (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) (A : Finset (Fin (m * n))) :
    let fiberG : Fin n → Finset (Fin m) := fun v => univ.filter (fun u => finProdFinEquiv (u, v) ∈ A)
    let fiberH : Fin m → Finset (Fin n) := fun u => univ.filter (fun v => finProdFinEquiv (u, v) ∈ A)
    (∑ v : Fin n, (cutEdges G (fiberG v)).ncard) +
      (∑ u : Fin m, (cutEdges H (fiberH u)).ncard) ≤
        (cutEdges (cartesianProd G H) A).ncard := by
  intro fiberG fiberH
  let EG : Type := Σ v : Fin n, {e : Sym2 (Fin m) // e ∈ cutEdges G (fiberG v)}
  let EH : Type := Σ u : Fin m, {e : Sym2 (Fin n) // e ∈ cutEdges H (fiberH u)}
  let Eall : Type := {e : Sym2 (Fin (m * n)) // e ∈ cutEdges (cartesianProd G H) A}
  have hcardG : Fintype.card EG = ∑ v : Fin n, (cutEdges G (fiberG v)).ncard := by
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Set.ncard_eq_toFinset_card', ← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Set.mem_toFinset.symm)
  have hcardH : Fintype.card EH = ∑ u : Fin m, (cutEdges H (fiberH u)).ncard := by
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Set.ncard_eq_toFinset_card', ← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Set.mem_toFinset.symm)
  have hcardAll : Fintype.card Eall = (cutEdges (cartesianProd G H) A).ncard := by
    rw [Set.ncard_eq_toFinset_card', ← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Set.mem_toFinset.symm)
  rw [← hcardG, ← hcardH, ← Fintype.card_sum, ← hcardAll]
  let φ : EG ⊕ EH → Eall
    | Sum.inl ⟨v, ⟨e, he⟩⟩ =>
        ⟨Sym2.map (fun u => finProdFinEquiv (u, v)) e, by
          induction e using Sym2.ind with
          | _ u₁ u₂ =>
            obtain ⟨hadj, ⟨a, haA, hamem⟩, ⟨b, hbAc, hbmem⟩⟩ := he
            refine ⟨(mem_edgeSet _).mpr ((cartesianProd_adj_iff G H u₁ u₂ v v).mpr
              (Or.inr ⟨rfl, (mem_edgeSet G).mp hadj⟩)), ?_, ?_⟩
            · exact ⟨finProdFinEquiv (a, v), (mem_filter.mp haA).2,
                Sym2.mem_map.mpr ⟨a, hamem, rfl⟩⟩
            · exact ⟨finProdFinEquiv (b, v),
                mem_compl.mpr (fun h => mem_compl.mp hbAc (mem_filter.mpr ⟨mem_univ _, h⟩)),
                Sym2.mem_map.mpr ⟨b, hbmem, rfl⟩⟩⟩
    | Sum.inr ⟨u, ⟨e, he⟩⟩ =>
        ⟨Sym2.map (fun v => finProdFinEquiv (u, v)) e, by
          induction e using Sym2.ind with
          | _ v₁ v₂ =>
            obtain ⟨hadj, ⟨a, haA, hamem⟩, ⟨b, hbAc, hbmem⟩⟩ := he
            refine ⟨(mem_edgeSet _).mpr ((cartesianProd_adj_iff G H u u v₁ v₂).mpr
              (Or.inl ⟨rfl, (mem_edgeSet H).mp hadj⟩)), ?_, ?_⟩
            · exact ⟨finProdFinEquiv (u, a), (mem_filter.mp haA).2,
                Sym2.mem_map.mpr ⟨a, hamem, rfl⟩⟩
            · exact ⟨finProdFinEquiv (u, b),
                mem_compl.mpr (fun h => mem_compl.mp hbAc (mem_filter.mpr ⟨mem_univ _, h⟩)),
                Sym2.mem_map.mpr ⟨b, hbmem, rfl⟩⟩⟩
  refine Fintype.card_le_of_injective φ ?_
  intro x y hxy
  have hval := congrArg Subtype.val hxy
  rcases x with ⟨v₁, ⟨e₁, he₁⟩⟩ | ⟨u₁, ⟨e₁, he₁⟩⟩ <;>
    rcases y with ⟨v₂, ⟨e₂, he₂⟩⟩ | ⟨u₂, ⟨e₂, he₂⟩⟩
  · induction e₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with
      | _ a₂ b₂ =>
        simp only [φ, Sym2.map_mk, Sym2.eq_iff] at hval
        rcases hval with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have p1 := Prod.mk.inj (finProdFinEquiv.injective h1)
          have p2 := Prod.mk.inj (finProdFinEquiv.injective h2)
          have hv : v₁ = v₂ := p1.2
          subst hv
          have ha : a₁ = a₂ := p1.1
          have hb : b₁ = b₂ := p2.1
          subst ha; subst hb; rfl
        · have p1 := Prod.mk.inj (finProdFinEquiv.injective h1)
          have p2 := Prod.mk.inj (finProdFinEquiv.injective h2)
          have hv : v₁ = v₂ := p1.2
          subst hv
          have heq : s(a₁, b₁) = s(a₂, b₂) := by rw [p1.1, p2.1, Sym2.eq_swap]
          exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Subtype.ext heq)))
  · induction e₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with
      | _ c₂ d₂ =>
        have hne : a₁ ≠ b₁ := ((mem_edgeSet G).mp he₁.1).ne
        simp only [φ, Sym2.map_mk, Sym2.eq_iff] at hval
        rcases hval with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have p1 := Prod.mk.inj (finProdFinEquiv.injective h1)
          have p2 := Prod.mk.inj (finProdFinEquiv.injective h2)
          exact (hne (p1.1.trans p2.1.symm)).elim
        · have p1 := Prod.mk.inj (finProdFinEquiv.injective h1)
          have p2 := Prod.mk.inj (finProdFinEquiv.injective h2)
          exact (hne (p1.1.trans p2.1.symm)).elim
  · induction e₁ using Sym2.ind with
    | _ c₁ d₁ =>
      induction e₂ using Sym2.ind with
      | _ a₂ b₂ =>
        have hne : a₂ ≠ b₂ := ((mem_edgeSet G).mp he₂.1).ne
        simp only [φ, Sym2.map_mk, Sym2.eq_iff] at hval
        rcases hval with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have p1 := Prod.mk.inj (finProdFinEquiv.injective h1)
          have p2 := Prod.mk.inj (finProdFinEquiv.injective h2)
          exact (hne (p1.1.symm.trans p2.1)).elim
        · have p1 := Prod.mk.inj (finProdFinEquiv.injective h1)
          have p2 := Prod.mk.inj (finProdFinEquiv.injective h2)
          exact (hne (p2.1.symm.trans p1.1)).elim
  · induction e₁ using Sym2.ind with
    | _ c₁ d₁ =>
      induction e₂ using Sym2.ind with
      | _ c₂ d₂ =>
        simp only [φ, Sym2.map_mk, Sym2.eq_iff] at hval
        rcases hval with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have p1 := Prod.mk.inj (finProdFinEquiv.injective h1)
          have p2 := Prod.mk.inj (finProdFinEquiv.injective h2)
          have hu : u₁ = u₂ := p1.1
          subst hu
          have hc : c₁ = c₂ := p1.2
          have hd : d₁ = d₂ := p2.2
          subst hc; subst hd; rfl
        · have p1 := Prod.mk.inj (finProdFinEquiv.injective h1)
          have p2 := Prod.mk.inj (finProdFinEquiv.injective h2)
          have hu : u₁ = u₂ := p1.1
          subst hu
          have heq : s(c₁, d₁) = s(c₂, d₂) := by rw [p1.2, p2.2, Sym2.eq_swap]
          exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Subtype.ext heq)))

private lemma ne_univ_of_card_lt {k : ℕ} {S : Finset (Fin k)} (h : S.card < k) : S ≠ univ := by
  intro heq; rw [heq, card_univ, Fintype.card_fin] at h; omega

private lemma card_lt_of_ne_univ {k : ℕ} {S : Finset (Fin k)} (h : S ≠ univ) : S.card < k := by
  have hle : S.card ≤ k := by simpa [Fintype.card_fin] using card_le_card (subset_univ S)
  by_contra hge
  exact h (Finset.eq_univ_of_card S (by simpa [Fintype.card_fin] using (show S.card = k by omega)))

/-- Xu–Yang (2006) edge-connectivity lower bound for Cartesian products:
if `G` (`m ≥ 2`) is `lamG`-edge-connected with minimum degree `≥ dG` and
`H` (`n ≥ 2`) is `lamH`-edge-connected with minimum degree `≥ dH` (`lamG, lamH ≥ 1`),
then `G □ H` is `min (min (lamG * n) (lamH * m)) (dG + dH)`-edge-connected. -/
theorem cartesian_edge_conn_ge {m n lamG lamH dG dH : ℕ}
    {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
    (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hlamG1 : 1 ≤ lamG) (hlamH1 : 1 ≤ lamH)
    (hlamG : IsEdgeConnected G lamG) (hlamH : IsEdgeConnected H lamH)
    (hdG : ∀ u : Fin m, dG ≤ G.degree u) (hdH : ∀ v : Fin n, dH ≤ H.degree v) :
    IsEdgeConnected (cartesianProd G H) (min (min (lamG * n) (lamH * m)) (dG + dH)) := by
  have hdG_pos : 1 ≤ dG ∨ dG = 0 := by omega
  -- Helper proving the cut bound under the assumption that no fiber is full
  have hmain : ∀ A : Finset (Fin (m * n)), A.Nonempty → A ≠ univ →
      (∀ u : Fin m, (univ.filter (fun v => finProdFinEquiv (u, v) ∈ A)).card < n) →
      (∀ v : Fin n, (univ.filter (fun u => finProdFinEquiv (u, v) ∈ A)).card < m) →
      min (min (lamG * n) (lamH * m)) (dG + dH) ≤ (cutEdges (cartesianProd G H) A).ncard := by
    intro A hAne _ hnoFullH hnoFullG
    let fiberG : Fin n → Finset (Fin m) := fun v => univ.filter (fun u => finProdFinEquiv (u, v) ∈ A)
    let fiberH : Fin m → Finset (Fin n) := fun u => univ.filter (fun v => finProdFinEquiv (u, v) ∈ A)
    have hsplit := cutEdges_cartesianProd_ge G H A
    let MG := univ.filter (fun v : Fin n => (fiberG v).Nonempty)
    let MH := univ.filter (fun u : Fin m => (fiberH u).Nonempty)
    obtain ⟨z₀, hz₀⟩ := hAne
    obtain ⟨⟨u₀, v₀⟩, rfl⟩ := finProdFinEquiv.surjective z₀
    have hMG_pos : 1 ≤ MG.card :=
      card_pos.mpr ⟨v₀, mem_filter.mpr ⟨mem_univ _, ⟨u₀, mem_filter.mpr ⟨mem_univ _, hz₀⟩⟩⟩⟩
    have hMH_pos : 1 ≤ MH.card :=
      card_pos.mpr ⟨u₀, mem_filter.mpr ⟨mem_univ _, ⟨v₀, mem_filter.mpr ⟨mem_univ _, hz₀⟩⟩⟩⟩
    have hEG_lam : MG.card * lamG ≤ ∑ v : Fin n, (cutEdges G (fiberG v)).ncard := by
      calc
        MG.card * lamG = ∑ _v ∈ MG, lamG := by simp
        _ ≤ ∑ v ∈ MG, (cutEdges G (fiberG v)).ncard := Finset.sum_le_sum fun v hv =>
            hlamG (fiberG v) (mem_filter.mp hv).2 (ne_univ_of_card_lt (hnoFullG v))
        _ ≤ ∑ v : Fin n, (cutEdges G (fiberG v)).ncard :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have hEH_lam : MH.card * lamH ≤ ∑ u : Fin m, (cutEdges H (fiberH u)).ncard := by
      calc
        MH.card * lamH = ∑ _u ∈ MH, lamH := by simp
        _ ≤ ∑ u ∈ MH, (cutEdges H (fiberH u)).ncard := Finset.sum_le_sum fun u hu =>
            hlamH (fiberH u) (mem_filter.mp hu).2 (ne_univ_of_card_lt (hnoFullH u))
        _ ≤ ∑ u : Fin m, (cutEdges H (fiberH u)).ncard :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have hfiberG_le : ∀ v : Fin n, (fiberG v).card ≤ MH.card := fun v =>
      card_le_card fun u hu => mem_filter.mpr ⟨mem_univ _, ⟨v, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩⟩⟩
    have hfiberH_le : ∀ u : Fin m, (fiberH u).card ≤ MG.card := fun u =>
      card_le_card fun v hv => mem_filter.mpr ⟨mem_univ _, ⟨u, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩⟩⟩
    have hdd : dG + dH ≤ (∑ v : Fin n, (cutEdges G (fiberG v)).ncard) +
        (∑ u : Fin m, (cutEdges H (fiberH u)).ncard) := by
      by_cases hHle : MH.card ≤ dG
      · have hEG_dG : MG.card * dG ≤ ∑ v : Fin n, (cutEdges G (fiberG v)).ncard := by
          calc
            MG.card * dG = ∑ _v ∈ MG, dG := by simp
            _ ≤ ∑ v ∈ MG, (cutEdges G (fiberG v)).ncard := Finset.sum_le_sum fun v hv =>
                small_subset_cut_ge hdG (fiberG v) (card_pos.mpr (mem_filter.mp hv).2)
                  ((hfiberG_le v).trans hHle)
            _ ≤ ∑ v : Fin n, (cutEdges G (fiberG v)).ncard :=
                Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        by_cases hGle : MG.card ≤ dH
        · have hEH_dH : MH.card * dH ≤ ∑ u : Fin m, (cutEdges H (fiberH u)).ncard := by
            calc
              MH.card * dH = ∑ _u ∈ MH, dH := by simp
              _ ≤ ∑ u ∈ MH, (cutEdges H (fiberH u)).ncard := Finset.sum_le_sum fun u hu =>
                  small_subset_cut_ge hdH (fiberH u) (card_pos.mpr (mem_filter.mp hu).2)
                    ((hfiberH_le u).trans hGle)
              _ ≤ ∑ u : Fin m, (cutEdges H (fiberH u)).ncard :=
                  Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          have h1 : dG ≤ MG.card * dG := by nlinarith
          have h2 : dH ≤ MH.card * dH := by nlinarith
          omega
        · have hMG_gt : dH + 1 ≤ MG.card := by omega
          have h1 : dG + dH ≤ MG.card * dG + MH.card * lamH := by
            have hdG1 : 1 ≤ dG := by omega
            nlinarith
          omega
      · by_cases hGle : MG.card ≤ dH
        · have hEH_dH : MH.card * dH ≤ ∑ u : Fin m, (cutEdges H (fiberH u)).ncard := by
            calc
              MH.card * dH = ∑ _u ∈ MH, dH := by simp
              _ ≤ ∑ u ∈ MH, (cutEdges H (fiberH u)).ncard := Finset.sum_le_sum fun u hu =>
                  small_subset_cut_ge hdH (fiberH u) (card_pos.mpr (mem_filter.mp hu).2)
                    ((hfiberH_le u).trans hGle)
              _ ≤ ∑ u : Fin m, (cutEdges H (fiberH u)).ncard :=
                  Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          have hMH_gt : dG + 1 ≤ MH.card := by omega
          have hdH1 : 1 ≤ dH := by omega
          have h1 : dG + dH ≤ MG.card * lamG + MH.card * dH := by nlinarith
          omega
        · have : dG + dH ≤ MG.card * lamG + MH.card * lamH := by nlinarith
          omega
    exact le_trans (min_le_right _ _) (hdd.trans hsplit)
  intro A hAne hAne_univ
  have hAlt : A.card < m * n := card_lt_of_ne_univ hAne_univ
  let fiberG : Fin n → Finset (Fin m) := fun v => univ.filter (fun u => finProdFinEquiv (u, v) ∈ A)
  let fiberH : Fin m → Finset (Fin n) := fun u => univ.filter (fun v => finProdFinEquiv (u, v) ∈ A)
  have hsplit := cutEdges_cartesianProd_ge G H A
  by_cases hfullH : ∃ u : Fin m, (fiberH u).card = n
  · obtain ⟨u₁, hu₁⟩ := hfullH
    have hu₁_univ : fiberH u₁ = univ := Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using hu₁)
    by_cases hempH : ∃ u : Fin m, fiberH u = ∅
    · obtain ⟨u₂, hu₂⟩ := hempH
      have hG_mixed : ∀ v : Fin n, (fiberG v).Nonempty ∧ (fiberG v).card < m := fun v => by
        have hv_in : v ∈ fiberH u₁ := hu₁_univ.symm ▸ mem_univ v
        have hmem1 : u₁ ∈ fiberG v := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv_in).2⟩
        have hnot2 : u₂ ∉ fiberG v := fun h => by
          have : v ∈ fiberH u₂ := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩
          rw [hu₂] at this; exact Finset.notMem_empty v this
        have hlt : (fiberG v).card < m := by
          have hsub : fiberG v ⊆ univ.erase u₂ := fun x hx =>
            mem_erase.mpr ⟨fun heq => hnot2 (heq ▸ hx), mem_univ _⟩
          have hle := card_le_card hsub
          rw [card_erase_of_mem (mem_univ u₂), card_univ, Fintype.card_fin] at hle
          omega
        exact ⟨⟨u₁, hmem1⟩, hlt⟩
      have hEG : lamG * n ≤ ∑ v : Fin n, (cutEdges G (fiberG v)).ncard := by
        calc
          lamG * n = ∑ _v : Fin n, lamG := by simp [mul_comm]
          _ ≤ ∑ v : Fin n, (cutEdges G (fiberG v)).ncard := Finset.sum_le_sum fun v _ =>
              hlamG (fiberG v) (hG_mixed v).1 (ne_univ_of_card_lt (hG_mixed v).2)
      exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (hEG.trans (le_trans (Nat.le_add_right _ _) hsplit)))
    · push Not at hempH
      rw [← cutEdges_compl_eq (cartesianProd G H) A]
      have hAc_ne : Aᶜ.Nonempty := by
        have : 0 < Aᶜ.card := by
          have := Finset.card_add_card_compl A; rw [Fintype.card_fin] at this; omega
        exact Finset.card_pos.mp this
      have hAc_lt : Aᶜ.card < m * n := by
        have := Finset.card_add_card_compl A; rw [Fintype.card_fin] at this
        have := card_pos.mpr hAne; omega
      have hnoFullH' : ∀ u : Fin m, (univ.filter (fun v => finProdFinEquiv (u, v) ∈ Aᶜ)).card < n := by
        intro u
        obtain ⟨v, hv⟩ := hempH u
        have hv' : v ∉ univ.filter (fun v => finProdFinEquiv (u, v) ∈ Aᶜ) := by
          simp [mem_compl, (mem_filter.mp hv).2]
        have hsub : univ.filter (fun v => finProdFinEquiv (u, v) ∈ Aᶜ) ⊆ univ.erase v := fun w hw =>
          mem_erase.mpr ⟨fun heq => hv' (heq ▸ hw), mem_univ _⟩
        have hle := card_le_card hsub
        rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at hle; omega
      have hnoFullG' : ∀ v : Fin n, (univ.filter (fun u => finProdFinEquiv (u, v) ∈ Aᶜ)).card < m := by
        intro v
        have hv_in : v ∈ fiberH u₁ := hu₁_univ.symm ▸ mem_univ v
        have hu1A : finProdFinEquiv (u₁, v) ∈ A := (mem_filter.mp hv_in).2
        have hu1' : u₁ ∉ univ.filter (fun u => finProdFinEquiv (u, v) ∈ Aᶜ) := by
          simp [mem_compl, hu1A]
        have hsub : univ.filter (fun u => finProdFinEquiv (u, v) ∈ Aᶜ) ⊆ univ.erase u₁ := fun w hw =>
          mem_erase.mpr ⟨fun heq => hu1' (heq ▸ hw), mem_univ _⟩
        have hle := card_le_card hsub
        rw [card_erase_of_mem (mem_univ u₁), card_univ, Fintype.card_fin] at hle; omega
      exact hmain Aᶜ hAc_ne (ne_univ_of_card_lt hAc_lt) hnoFullH' hnoFullG'
  · push Not at hfullH
    have hnoFullH : ∀ u : Fin m, (fiberH u).card < n := fun u => by
      have hle : (fiberH u).card ≤ n := by simpa [Fintype.card_fin] using card_le_card (subset_univ (fiberH u))
      have hne := hfullH u; omega
    by_cases hfullG : ∃ v : Fin n, (fiberG v).card = m
    · obtain ⟨v₁, hv₁⟩ := hfullG
      have hv₁_univ : fiberG v₁ = univ := Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using hv₁)
      by_cases hempG : ∃ v : Fin n, fiberG v = ∅
      · obtain ⟨v₂, hv₂⟩ := hempG
        have hH_mixed : ∀ u : Fin m, (fiberH u).Nonempty ∧ (fiberH u).card < n := fun u => by
          have hu_in : u ∈ fiberG v₁ := hv₁_univ.symm ▸ mem_univ u
          exact ⟨⟨v₁, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu_in).2⟩⟩, hnoFullH u⟩
        have hEH : lamH * m ≤ ∑ u : Fin m, (cutEdges H (fiberH u)).ncard := by
          calc
            lamH * m = ∑ _u : Fin m, lamH := by simp [mul_comm]
            _ ≤ ∑ u : Fin m, (cutEdges H (fiberH u)).ncard := Finset.sum_le_sum fun u _ =>
                hlamH (fiberH u) (hH_mixed u).1 (ne_univ_of_card_lt (hH_mixed u).2)
        exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (hEH.trans (le_trans (Nat.le_add_left _ _) hsplit)))
      · push Not at hempG
        rw [← cutEdges_compl_eq (cartesianProd G H) A]
        have hAc_ne : Aᶜ.Nonempty := by
          have : 0 < Aᶜ.card := by
            have := Finset.card_add_card_compl A; rw [Fintype.card_fin] at this; omega
          exact Finset.card_pos.mp this
        have hAc_lt : Aᶜ.card < m * n := by
          have := Finset.card_add_card_compl A; rw [Fintype.card_fin] at this
          have := card_pos.mpr hAne; omega
        have hnoFullH' : ∀ u : Fin m, (univ.filter (fun v => finProdFinEquiv (u, v) ∈ Aᶜ)).card < n := by
          intro u
          have hu_in : u ∈ fiberG v₁ := hv₁_univ.symm ▸ mem_univ u
          have hv1A : finProdFinEquiv (u, v₁) ∈ A := (mem_filter.mp hu_in).2
          have hv1' : v₁ ∉ univ.filter (fun v => finProdFinEquiv (u, v) ∈ Aᶜ) := by
            simp [mem_compl, hv1A]
          have hsub : univ.filter (fun v => finProdFinEquiv (u, v) ∈ Aᶜ) ⊆ univ.erase v₁ := fun w hw =>
            mem_erase.mpr ⟨fun heq => hv1' (heq ▸ hw), mem_univ _⟩
          have hle := card_le_card hsub
          rw [card_erase_of_mem (mem_univ v₁), card_univ, Fintype.card_fin] at hle; omega
        have hnoFullG' : ∀ v : Fin n, (univ.filter (fun u => finProdFinEquiv (u, v) ∈ Aᶜ)).card < m := by
          intro v
          obtain ⟨u, hu⟩ := hempG v
          have hu' : u ∉ univ.filter (fun u => finProdFinEquiv (u, v) ∈ Aᶜ) := by
            simp [mem_compl, (mem_filter.mp hu).2]
          have hsub : univ.filter (fun u => finProdFinEquiv (u, v) ∈ Aᶜ) ⊆ univ.erase u := fun w hw =>
            mem_erase.mpr ⟨fun heq => hu' (heq ▸ hw), mem_univ _⟩
          have hle := card_le_card hsub
          rw [card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin] at hle; omega
        exact hmain Aᶜ hAc_ne (ne_univ_of_card_lt hAc_lt) hnoFullH' hnoFullG'
    · push Not at hfullG
      have hnoFullG : ∀ v : Fin n, (fiberG v).card < m := fun v => by
        have hle : (fiberG v).card ≤ m := by simpa [Fintype.card_fin] using card_le_card (subset_univ (fiberG v))
        have hne := hfullG v; omega
      exact hmain A hAne hAne_univ hnoFullH hnoFullG

/-- Every half-connected Cartesian product `G □ H` obeys the Xu–Yang logarithmic bound
`2 ^ (L + 1) ≤ (L + 2) * (m * n) ^ 2`. -/
theorem half_cartesian_edge_conn_bound {m n lamG lamH dG dH : ℕ}
    {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
    (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hlamG1 : 1 ≤ lamG) (hlamH1 : 1 ≤ lamH)
    (hlamG : IsEdgeConnected G lamG) (hlamH : IsEdgeConnected H lamH)
    (hdG : ∀ u : Fin m, dG ≤ G.degree u) (hdH : ∀ v : Fin n, dH ≤ H.degree v)
    (hhalf : IsHalfConnected (cartesianProd G H)) :
    let L := min (min (lamG * n) (lamH * m)) (dG + dH)
    2 ^ (L + 1) ≤ (L + 2) * (m * n) ^ 2 := by
  intro L
  have hL : IsEdgeConnected (cartesianProd G H) L :=
    cartesian_edge_conn_ge hm hn hlamG1 hlamH1 hlamG hlamH hdG hdH
  by_contra hlt
  push Not at hlt
  exact (edge_conn_gt_half (by nlinarith) hL hlt).2 hhalf

/-! ### Part 3: Rook's graphs `K_a □ K_b` (`a + b ≤ 17`) & Hamming graphs `H(d, q)` -/

private lemma top_deg_ge {k : ℕ} :
    ∀ v : Fin k, k - 1 ≤ @SimpleGraph.degree (Fin k) (⊤ : SimpleGraph (Fin k)) v
      (@Subtype.fintype _ _ (fun _ => Classical.propDecidable _) _) := fun v => by
  have h1 : (⊤ : SimpleGraph (Fin k)).degree v = k - 1 := by
    rw [← card_neighborFinset_eq_degree]
    have hnb : (⊤ : SimpleGraph (Fin k)).neighborFinset v = univ.erase v := by
      ext w; simp [ne_comm]
    rw [hnb, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
  rw [degree_inst_eq (⊤ : SimpleGraph (Fin k)) v _ _]
  exact le_of_eq h1.symm

/-- The complete graph `K_k` (`⊤ : SimpleGraph (Fin k)`) is `(k - 1)`-edge-connected. -/
private lemma top_edge_conn {k : ℕ} (hk : 2 ≤ k) :
    IsEdgeConnected (⊤ : SimpleGraph (Fin k)) (k - 1) := by
  intro A hAne hAne_univ
  have hAlt : A.card < k := card_lt_of_ne_univ hAne_univ
  exact small_subset_cut_ge top_deg_ge A (card_pos.mpr hAne) (by omega)

/-- The Rook's graph `K_a □ K_b` on `Fin (a * b)`. -/
def rooksGraph (a b : ℕ) : SimpleGraph (Fin (a * b)) :=
  cartesianProd (⊤ : SimpleGraph (Fin a)) (⊤ : SimpleGraph (Fin b))

/-- Every Rook's graph `K_a □ K_b` (`a, b ≥ 2`) is `(a + b - 2)`-edge-connected. -/
theorem rooksGraph_edge_conn {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    IsEdgeConnected (rooksGraph a b) (a + b - 2) := by
  have hxy := cartesian_edge_conn_ge ha hb (by omega) (by omega)
    (top_edge_conn ha) (top_edge_conn hb) (top_deg_ge (k := a)) (top_deg_ge (k := b))
  have hmin : min (min ((a - 1) * b) ((b - 1) * a)) ((a - 1) + (b - 1)) = a + b - 2 := by
    have h1 : (a - 1) + (b - 1) ≤ (a - 1) * b := by
      zify [show 1 ≤ a by omega, show 1 ≤ b by omega]; nlinarith
    have h2 : (a - 1) + (b - 1) ≤ (b - 1) * a := by
      zify [show 1 ≤ a by omega, show 1 ≤ b by omega]; nlinarith
    omega
  simpa [rooksGraph, hmin] using hxy

/-- Every half-connected Rook's graph `K_a □ K_b` (`a, b ≥ 2`) satisfies
`2 ^ (a + b - 1) ≤ (a + b) * (a * b) ^ 2`. -/
theorem half_rooksGraph_bound {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hhalf : IsHalfConnected (rooksGraph a b)) :
    2 ^ (a + b - 1) ≤ (a + b) * (a * b) ^ 2 := by
  have hec := rooksGraph_edge_conn ha hb
  by_contra hlt
  push Not at hlt
  have hlt' : (a + b - 2 + 2) * (a * b) ^ 2 < 2 ^ (a + b - 2 + 1) := by
    have h1 : a + b - 2 + 1 = a + b - 1 := by omega
    have h2 : a + b - 2 + 2 = a + b := by omega
    rwa [h1, h2]
  exact (edge_conn_gt_half (by nlinarith) hec hlt').2 hhalf

private lemma rooks_threshold_ineq {s : ℕ} (hs : 18 ≤ s) :
    s * s ^ 4 < 16 * 2 ^ (s - 1) := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases h18 : s < 18
    · have hs18 : s + 1 = 18 := by omega
      rw [hs18]; norm_num
    · have ih' := ih (by omega)
      have hpow : 2 ^ (s + 1 - 1) = 2 * 2 ^ (s - 1) := by
        have : s + 1 - 1 = (s - 1) + 1 := by omega
        rw [this, pow_succ']
      rw [hpow]
      have hgrow : (s + 1) * (s + 1) ^ 4 ≤ 2 * (s * s ^ 4) := by
        have h1 : (s + 1) * (s + 1) ^ 4 = s ^ 5 + 5 * s ^ 4 + 10 * s ^ 3 + 10 * s ^ 2 + 5 * s + 1 := by ring
        have h2 : 2 * (s * s ^ 4) = 2 * s ^ 5 := by ring
        rw [h1, h2]
        have : 18 ≤ s := by omega
        nlinarith [sq_nonneg s, pow_nonneg (Nat.zero_le s) 3, pow_nonneg (Nat.zero_le s) 4]
      omega

/-- Every half-connected Rook's graph `K_a □ K_b` (`a, b ≥ 2`) has `a + b ≤ 17`
(leaving at most finitely many pairs). -/
theorem half_rooksGraph_sum_le_17 {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hhalf : IsHalfConnected (rooksGraph a b)) :
    a + b ≤ 17 := by
  by_contra hgt
  have hs : 18 ≤ a + b := by omega
  have hbound := half_rooksGraph_bound ha hb hhalf
  have hamgm : 4 * (a * b) ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg ((a : ℤ) - b)]
  have hsq : 16 * (a * b) ^ 2 ≤ (a + b) ^ 4 := by
    calc
      16 * (a * b) ^ 2 = (4 * (a * b)) ^ 2 := by ring
      _ ≤ ((a + b) ^ 2) ^ 2 := Nat.pow_le_pow_left hamgm 2
      _ = (a + b) ^ 4 := by ring
  have hmul : 16 * 2 ^ (a + b - 1) ≤ (a + b) * (a + b) ^ 4 := by
    calc
      16 * 2 ^ (a + b - 1) ≤ 16 * ((a + b) * (a * b) ^ 2) := Nat.mul_le_mul_left 16 hbound
      _ = (a + b) * (16 * (a * b) ^ 2) := by ring
      _ ≤ (a + b) * (a + b) ^ 4 := Nat.mul_le_mul_left _ hsq
  have hlt := rooks_threshold_ineq hs
  omega

/-- The Hamming graph `H(d, q) = K_q □ ... □ K_q` (`d` factors) on `Fin (q ^ d)`. -/
def hammingGraph (q : ℕ) : (d : ℕ) → SimpleGraph (Fin (q ^ d))
  | 0 => ⊥
  | d + 1 => cartesianProd (hammingGraph q d) (⊤ : SimpleGraph (Fin q))

private lemma hammingGraph_degree (q d : ℕ) (_hq : 1 ≤ q) :
    ∀ v : Fin (q ^ d), @SimpleGraph.degree (Fin (q ^ d)) (hammingGraph q d) v
      (@Subtype.fintype _ _ (fun _ => Classical.propDecidable _) _) = d * (q - 1) := by
  induction d with
  | zero =>
    intro v
    have h1 : (hammingGraph q 0).degree v = 0 := by
      rw [← card_neighborFinset_eq_degree]
      have hem : (hammingGraph q 0).neighborFinset v = ∅ := by
        ext w; rw [mem_neighborFinset]
        exact ⟨fun h => False.elim h, fun h => False.elim (Finset.notMem_empty w h)⟩
      rw [hem, card_empty]
    rw [degree_inst_eq (hammingGraph q 0) v _ _, h1, zero_mul]
  | succ d ih =>
    intro v
    obtain ⟨⟨u, w⟩, rfl⟩ := finProdFinEquiv.surjective v
    have hcd := cartesianProd_degree (hammingGraph q d) (⊤ : SimpleGraph (Fin q)) u w
    have htop : (⊤ : SimpleGraph (Fin q)).degree w = q - 1 := by
      rw [← card_neighborFinset_eq_degree]
      have hnb : (⊤ : SimpleGraph (Fin q)).neighborFinset w = univ.erase w := by
        ext z; simp [ne_comm]
      rw [hnb, card_erase_of_mem (mem_univ w), card_univ, Fintype.card_fin]
    have h1 : (hammingGraph q (d + 1)).degree (finProdFinEquiv (u, w)) = (d + 1) * (q - 1) := by
      change (cartesianProd (hammingGraph q d) (⊤ : SimpleGraph (Fin q))).degree (finProdFinEquiv (u, w)) = _
      rw [hcd, degree_inst_eq (hammingGraph q d) u _ _, ih u,
          degree_inst_eq (⊤ : SimpleGraph (Fin q)) w _ _, htop]
      ring
    rwa [degree_inst_eq (hammingGraph q (d + 1)) (finProdFinEquiv (u, w)) _ _] at h1

/-- Every Hamming graph `H(d, q)` (`q ≥ 2, d ≥ 1`) is `d * (q - 1)`-edge-connected. -/
theorem hammingGraph_edge_conn {q d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) :
    IsEdgeConnected (hammingGraph q d) (d * (q - 1)) := by
  induction d with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero =>
      intro A hAne hAne_univ
      have hAlt : A.card < 1 * q := by simpa using card_lt_of_ne_univ hAne_univ
      let e : Fin (q ^ 1) ≃ Fin q :=
        { toFun := fun x => ((finProdFinEquiv (m := 1) (n := q)).symm x).2
          invFun := fun v => finProdFinEquiv (m := 1) (n := q) (0, v)
          left_inv := fun x => by
            obtain ⟨⟨u, v⟩, hx⟩ := (finProdFinEquiv (m := 1) (n := q)).surjective x
            have hu : u = 0 := Subsingleton.elim u 0
            subst hu
            change finProdFinEquiv (m := 1) (n := q) (0, ((finProdFinEquiv (m := 1) (n := q)).symm x).2) = x
            rw [← hx, Equiv.symm_apply_apply]
          right_inv := fun v => by
            change ((finProdFinEquiv (m := 1) (n := q)).symm (finProdFinEquiv (m := 1) (n := q) (0, v))).2 = v
            rw [Equiv.symm_apply_apply] }
      let B : Finset (Fin q) := A.image e
      have hBne : B.Nonempty := hAne.image e
      have hBlt : B.card < q := by
        dsimp only [B]
        rw [Finset.card_image_of_injective _ e.injective]
        simpa using hAlt
      have hcut_eq : (cutEdges (hammingGraph q 1) A).ncard =
          (cutEdges (⊤ : SimpleGraph (Fin q)) B).ncard := by
        refine Set.ncard_congr (fun s _ => Sym2.map e s) ?_ ?_ ?_
        · intro s hs
          induction s using Sym2.ind with
          | _ x y =>
            obtain ⟨hadj, ⟨a, haA, hamem⟩, ⟨b, hbAc, hbmem⟩⟩ := hs
            obtain ⟨⟨ux, vx⟩, hx⟩ := (finProdFinEquiv (m := 1) (n := q)).surjective x
            obtain ⟨⟨uy, vy⟩, hy⟩ := (finProdFinEquiv (m := 1) (n := q)).surjective y
            have hux : ux = 0 := Subsingleton.elim ux 0
            have huy : uy = 0 := Subsingleton.elim uy 0
            subst hux; subst huy
            have hex : e x = vx := by
              change ((finProdFinEquiv (m := 1) (n := q)).symm x).2 = vx
              rw [← hx, Equiv.symm_apply_apply]
            have hey : e y = vy := by
              change ((finProdFinEquiv (m := 1) (n := q)).symm y).2 = vy
              rw [← hy, Equiv.symm_apply_apply]
            have htop_adj : (⊤ : SimpleGraph (Fin q)).Adj vx vy := by
              have hadj' : (cartesianProd (⊥ : SimpleGraph (Fin 1)) (⊤ : SimpleGraph (Fin q))).Adj
                  x y := (mem_edgeSet _).mp hadj
              have h1 : (cartesianProd (⊥ : SimpleGraph (Fin 1)) (⊤ : SimpleGraph (Fin q))).Adj
                  (finProdFinEquiv (m := 1) (n := q) (0, vx))
                  (finProdFinEquiv (m := 1) (n := q) (0, vy)) := by
                rw [hx, hy]
                exact hadj'
              rcases (cartesianProd_adj_iff _ _ _ _ _ _).mp h1 with ⟨_, h⟩ | ⟨_, h⟩
              · exact h
              · exact False.elim h
            refine ⟨(mem_edgeSet _).mpr (by simpa [hex, hey] using htop_adj), ?_, ?_⟩
            · exact ⟨e a, mem_image_of_mem e haA, Sym2.mem_map.mpr ⟨a, hamem, rfl⟩⟩
            · refine ⟨e b, mem_compl.mpr (fun hm => ?_), Sym2.mem_map.mpr ⟨b, hbmem, rfl⟩⟩
              obtain ⟨z, hzA, hze⟩ := mem_image.mp hm
              exact mem_compl.mp hbAc (e.injective hze ▸ hzA)
        · intro s₁ s₂ _ _ heq
          have h := congrArg (Sym2.map e.symm) heq
          rw [Sym2.map_map, Sym2.map_map, Equiv.symm_comp_self, Sym2.map_id] at h
          exact h
        · intro s hs
          induction s using Sym2.ind with
          | _ v₁ v₂ =>
            obtain ⟨hadj, ⟨a, haB, hamem⟩, ⟨b, hbBc, hbmem⟩⟩ := hs
            refine ⟨s(e.symm v₁, e.symm v₂), ?_, by simp⟩
            refine ⟨(mem_edgeSet _).mpr ((cartesianProd_adj_iff (⊥ : SimpleGraph (Fin 1))
              (⊤ : SimpleGraph (Fin q)) 0 0 v₁ v₂).mpr (Or.inl ⟨rfl, (mem_edgeSet _).mp hadj⟩)), ?_, ?_⟩
            · obtain ⟨z, hzA, hze⟩ := mem_image.mp haB
              have hz : z = e.symm a := by rw [← hze, Equiv.symm_apply_apply]
              refine ⟨e.symm a, hz ▸ hzA, ?_⟩
              rcases Sym2.mem_iff.mp hamem with rfl | rfl
              · exact Sym2.mem_mk_left _ _
              · exact Sym2.mem_mk_right _ _
            · refine ⟨e.symm b, mem_compl.mpr (fun h => ?_), ?_⟩
              · have hbB : b ∈ B := by
                  have hmem := mem_image_of_mem e h
                  simpa [B] using hmem
                exact mem_compl.mp hbBc hbB
              rcases Sym2.mem_iff.mp hbmem with rfl | rfl
              · exact Sym2.mem_mk_left _ _
              · exact Sym2.mem_mk_right _ _
      rw [hcut_eq]
      simpa using top_edge_conn hq B hBne (ne_univ_of_card_lt hBlt)
    | succ d' =>
      have hd1 : 1 ≤ d' + 1 := by omega
      have ih' := ih hd1
      have hq_pow : 2 ≤ q ^ (d' + 1) := by
        calc 2 ≤ q ^ 1 := by simpa using hq
          _ ≤ q ^ (d' + 1) := Nat.pow_le_pow_right (by omega) hd1
      have hxy := cartesian_edge_conn_ge hq_pow hq
        (Nat.mul_pos hd1 (by omega)) (by omega) ih' (top_edge_conn hq)
        (fun u => le_of_eq (hammingGraph_degree q (d' + 1) (by omega) u).symm)
        (top_deg_ge (k := q))
      have hpow_ge : d' + 2 ≤ q ^ (d' + 1) := by
        clear ih ih' hxy hq_pow hd hd1
        induction d' with
        | zero => simpa using hq
        | succ k ihk =>
          rw [pow_succ]
          have : 2 * (k + 2) ≤ q ^ (k + 1) * q := by nlinarith
          omega
      have hmin : min (min ((d' + 1) * (q - 1) * q) ((q - 1) * q ^ (d' + 1)))
          ((d' + 1) * (q - 1) + (q - 1)) = (d' + 2) * (q - 1) := by
        have h1 : (d' + 1) * (q - 1) + (q - 1) = (d' + 2) * (q - 1) := by ring
        have h2 : (d' + 2) * (q - 1) ≤ (d' + 1) * (q - 1) * q := by
          have : d' + 2 ≤ (d' + 1) * q := by nlinarith
          calc
            (d' + 2) * (q - 1) ≤ ((d' + 1) * q) * (q - 1) := Nat.mul_le_mul_right _ this
            _ = (d' + 1) * (q - 1) * q := by ring
        have h3 : (d' + 2) * (q - 1) ≤ (q - 1) * q ^ (d' + 1) := by
          rw [mul_comm (q - 1)]
          exact Nat.mul_le_mul_right (q - 1) hpow_ge
        omega
      rw [hmin] at hxy
      exact hxy

/-- Every half-connected Hamming graph `H(d, q)` (`q ≥ 2, d ≥ 1`) satisfies
`2 ^ (d * (q - 1) + 1) ≤ (d * (q - 1) + 2) * (q ^ d) ^ 2`. -/
theorem half_hammingGraph_bound {q d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d)
    (hhalf : IsHalfConnected (hammingGraph q d)) :
    2 ^ (d * (q - 1) + 1) ≤ (d * (q - 1) + 2) * (q ^ d) ^ 2 := by
  have hec := hammingGraph_edge_conn hq hd
  have hq2 : 2 ≤ q ^ d := by
    calc 2 ≤ q ^ 1 := by simpa using hq
      _ ≤ q ^ d := Nat.pow_le_pow_right (by omega) hd
  by_contra hlt
  push Not at hlt
  exact (edge_conn_gt_half hq2 hec hlt).2 hhalf

private lemma pow2_gt_three_mul_sq {q : ℕ} (hq : 9 ≤ q) :
    3 * q ^ 2 < 2 ^ (q - 1) := by
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases h9 : q < 9
    · have hq9 : q + 1 = 9 := by omega
      rw [hq9]; norm_num
    · have ih' := ih (by omega)
      have hpow : 2 ^ (q + 1 - 1) = 2 * 2 ^ (q - 1) := by
        have : q + 1 - 1 = (q - 1) + 1 := by omega
        rw [this, pow_succ']
      rw [hpow]
      have hgrow : 3 * (q + 1) ^ 2 ≤ 2 * (3 * q ^ 2) := by
        have : 9 ≤ q := by omega
        nlinarith
      omega

private lemma hamming_threshold_ineq {q d : ℕ} (hq : 9 ≤ q) (hd : 2 ≤ d) :
    (d * (q - 1) + 2) * (q ^ d) ^ 2 < 2 ^ (d * (q - 1) + 1) := by
  have hq3 := pow2_gt_three_mul_sq hq
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases h2 : d < 2
    · have hd2 : d + 1 = 2 := by omega
      rw [hd2]
      have hbase : ∀ x : ℕ, 9 ≤ x → (2 * (x - 1) + 2) * (x ^ 2) ^ 2 < 2 ^ (2 * (x - 1) + 1) := by
        intro x hx
        induction x with
        | zero => omega
        | succ x ihx =>
          by_cases h9 : x < 9
          · have hx9 : x + 1 = 9 := by omega
            rw [hx9]; norm_num
          · have ihx' := ihx (by omega)
            have hpow : 2 ^ (2 * (x + 1 - 1) + 1) = 4 * 2 ^ (2 * (x - 1) + 1) := by
              have hexp : 2 * (x + 1 - 1) + 1 = (2 * (x - 1) + 1) + 2 := by omega
              rw [hexp, pow_add]; ring
            have hmul : (2 * (x + 1 - 1) + 2) * ((x + 1) ^ 2) ^ 2 ≤
                4 * ((2 * (x - 1) + 2) * (x ^ 2) ^ 2) := by
              have hl : 2 * (x + 1 - 1) + 2 = 2 * (x + 1) := by omega
              have hr : 2 * (x - 1) + 2 = 2 * x := by omega
              rw [hl, hr]
              have h1 : 2 * (x + 1) * ((x + 1) ^ 2) ^ 2 =
                  2 * x ^ 5 + 10 * x ^ 4 + 20 * x ^ 3 + 20 * x ^ 2 + 10 * x + 2 := by ring
              have h2 : 4 * (2 * x * (x ^ 2) ^ 2) = 8 * x ^ 5 := by ring
              rw [h1, h2]
              have hx9' : 9 ≤ x := by omega
              nlinarith [sq_nonneg x, pow_nonneg (Nat.zero_le x) 3, pow_nonneg (Nat.zero_le x) 4]
            rw [hpow]; omega
      exact hbase q hq
    · have ih' := ih (by omega)
      have hpow : 2 ^ ((d + 1) * (q - 1) + 1) = 2 ^ (q - 1) * 2 ^ (d * (q - 1) + 1) := by
        rw [← pow_add]
        congr 1; ring
      have hqpow : (q ^ (d + 1)) ^ 2 = q ^ 2 * (q ^ d) ^ 2 := by ring
      rw [hpow, hqpow]
      have hlin : (d + 1) * (q - 1) + 2 ≤ 3 * (d * (q - 1) + 2) := by
        have : 2 ≤ d := by omega
        nlinarith
      calc
        ((d + 1) * (q - 1) + 2) * (q ^ 2 * (q ^ d) ^ 2)
            ≤ (3 * (d * (q - 1) + 2)) * (q ^ 2 * (q ^ d) ^ 2) := Nat.mul_le_mul_right _ hlin
        _ = (3 * q ^ 2) * ((d * (q - 1) + 2) * (q ^ d) ^ 2) := by ring
        _ < 2 ^ (q - 1) * 2 ^ (d * (q - 1) + 1) :=
            Nat.mul_lt_mul_of_lt_of_lt hq3 ih'

/-- No Hamming graph `H(d, q)` with alphabet size `q ≥ 9` and dimension `d ≥ 2`
is half-connected. -/
theorem hammingGraph_large_alphabet_not_half {q d : ℕ} (hq : 9 ≤ q) (hd : 2 ≤ d) :
    ¬ IsHalfConnected (hammingGraph q d) := by
  intro hhalf
  have h1 := half_hammingGraph_bound (by omega) (by omega) hhalf
  have h2 := hamming_threshold_ineq hq hd
  omega

end OMA.S_half_connected_spanning_subgraphs.CartesianProduct
