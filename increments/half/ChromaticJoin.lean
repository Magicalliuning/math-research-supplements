import JoinObstruction

/-! Unified chromatic parity obstruction for power-of-two chromatic lower
bounds and graph joins.

Main results:
* `atLeast_edges_ge_choose`: if `AtLeast G a`, then `a.choose 2 ≤ |E(G)|`.
* `properCount_join_general`: for arbitrary finite simple graphs `H₁, H₂`
  with `AtLeast H₁ a₁` and `AtLeast H₂ a₂`,
  `properCount (graphJoin H₁ H₂) (a₁ + a₂) = properCount H₁ a₁ * properCount H₂ a₂`.
* `odd_pow2_chromatic_not_half`: for any `s ≥ 2` and any finite simple graph `G`
  with `AtLeast G (2 ^ s)` and `Odd (properCount G (2 ^ s))`, `¬ IsHalfConnected G`
  (with the edge-count lower bound discharged automatically from
  `atLeast_edges_ge_choose`).
* Corollaries: `unique_pow2_colorable_not_half`, `odd_join_pair_not_half`,
  `complete_multipartite_pow2_not_half`, `complete_join_oddCycle_not_half`,
  and `complete_join_two_oddCycles_not_half`. -/
namespace OMA.S_half_connected_spanning_subgraphs.ChromaticJoin
open SimpleGraph Finset Colors Joins
open scoped Classical

private lemma choose_two_eq_top_edge_card (a : ℕ) :
    a.choose 2 = (⊤ : SimpleGraph (Fin a)).edgeSet.ncard := by
  rw [Nat.choose_two_right, top_edge_card]

private lemma atLeast_pos_order {n a : ℕ} {G : SimpleGraph (Fin n)}
    (ha : 0 < a) (hG : AtLeast G a) : 0 < n := by
  by_contra hn
  have hz : n = 0 := by omega
  subst hz
  have hle := hG Empty (fun i => i.elim0) (fun i => i.elim0)
  simp only [Fintype.card_empty] at hle
  omega

/-- Every graph requiring at least `a` colors has at least `a.choose 2` edges. -/
theorem atLeast_edges_ge_choose {n a : ℕ} {G : SimpleGraph (Fin n)}
    (hG : AtLeast G a) : a.choose 2 ≤ G.edgeSet.ncard := by
  let properParts : Finset (Partition n) :=
    univ.filter (fun p : Partition n => internal G p = 0)
  have hne : properParts.Nonempty := by
    refine ⟨⊥, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    rw [internal_eq_zero_iff]
    exact fun x y hxy hrel => hxy.ne hrel
  obtain ⟨p, hp_mem, hp_min⟩ := properParts.exists_min_image blocks hne
  have hpi : internal G p = 0 := (mem_filter.mp hp_mem).2
  have hpi_iff : ∀ x y, G.Adj x y → ¬ p.r x y := (internal_eq_zero_iff G p).mp hpi
  have ha_le : a ≤ blocks p := by
    have hb := budget hG p
    rw [hpi, add_zero] at hb
    exact hb
  -- Every two distinct color classes in `p` must have an edge between them.
  have hex_edge : ∀ x y : Quotient p, x ≠ y →
      ∃ u v : Fin n, G.Adj u v ∧ Quotient.mk p u = x ∧ Quotient.mk p v = y := by
    intro x y hxy
    by_contra hnone
    push Not at hnone
    let q : Partition n :=
      { r := fun u v => p.r u v ∨
          (Quotient.mk p u = x ∧ Quotient.mk p v = y) ∨
          (Quotient.mk p u = y ∧ Quotient.mk p v = x)
        iseqv := by
          refine ⟨fun u => Or.inl (p.refl u), ?_, ?_⟩
          · rintro u v (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact Or.inl (p.symm h)
            · exact Or.inr (Or.inr ⟨h2, h1⟩)
            · exact Or.inr (Or.inl ⟨h2, h1⟩)
          · rintro u v w h1 h2
            rcases h1 with h1 | ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
            rcases h2 with h2 | ⟨hv', hw⟩ | ⟨hv', hw⟩
            · exact Or.inl (p.trans h1 h2)
            · exact Or.inr (Or.inl ⟨(Quotient.sound h1).trans hv', hw⟩)
            · exact Or.inr (Or.inr ⟨(Quotient.sound h1).trans hv', hw⟩)
            · exact Or.inr (Or.inl ⟨hu, (Quotient.sound h2).symm.trans hv⟩)
            · exact (hxy (hv'.symm.trans hv)).elim
            · exact Or.inl (Quotient.exact (hu.trans hw.symm))
            · exact Or.inr (Or.inr ⟨hu, (Quotient.sound h2).symm.trans hv⟩)
            · exact Or.inl (Quotient.exact (hu.trans hw.symm))
            · exact (hxy (hv.symm.trans hv')).elim }
    have hqi : internal G q = 0 := by
      rw [internal_eq_zero_iff]
      intro u v huv hrel
      rcases hrel with h | ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact hpi_iff u v huv h
      · exact hnone u v huv hu hv
      · exact hnone v u huv.symm hv hu
    have hq_mem : q ∈ properParts := mem_filter.mpr ⟨mem_univ _, hqi⟩
    have hge : blocks p ≤ blocks q := hp_min q hq_mem
    let : Fintype (Quotient p) := Fintype.ofFinite _
    let : Fintype (Quotient q) := Fintype.ofFinite _
    let proj : Quotient p → Quotient q :=
      Quotient.lift (Quotient.mk q) (fun u v h => Quotient.sound (Or.inl h))
    have hsurj : Function.Surjective proj := by
      intro z
      obtain ⟨u, rfl⟩ := Quotient.mk_surjective z
      exact ⟨Quotient.mk p u, rfl⟩
    have hnot_inj : ¬ Function.Injective proj := by
      intro hinj
      obtain ⟨u, rfl⟩ := Quotient.mk_surjective x
      obtain ⟨v, rfl⟩ := Quotient.mk_surjective y
      exact hxy (hinj (Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    have hcard_le : Fintype.card (Quotient q) ≤ Fintype.card (Quotient p) :=
      Fintype.card_le_of_surjective proj hsurj
    have hcard_eq : Fintype.card (Quotient p) = Fintype.card (Quotient q) := by
      have : Fintype.card (Quotient p) ≤ Fintype.card (Quotient q) := by
        unfold blocks at hge
        rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hge
      omega
    have hbij : Function.Bijective proj :=
      (Fintype.bijective_iff_surjective_and_card proj).mpr ⟨hsurj, hcard_eq⟩
    exact hnot_inj hbij.1
  -- Surject `G.edgeSet` onto the edge set of the complete graph on `Quotient p`.
  let e0 : Quotient p ≃ Fin (blocks p) :=
    Fintype.equivFinOfCardEq (by
      unfold blocks
      rw [Nat.card_eq_fintype_card])
  let φ : G.edgeSet → (⊤ : SimpleGraph (Fin (blocks p))).edgeSet :=
    fun ⟨e, he⟩ =>
      ⟨e.map (fun u => e0 (Quotient.mk p u)), by
        induction e using Sym2.inductionOn with
        | _ u v =>
          have huv : G.Adj u v := (mem_edgeSet _).mp he
          change (e0 (Quotient.mk p u)) ≠ (e0 (Quotient.mk p v))
          intro h
          exact hpi_iff u v huv (Quotient.exact (e0.injective h))⟩
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ i j =>
      have hij : i ≠ j := (mem_edgeSet _).mp he
      have hne : e0.symm i ≠ e0.symm j := e0.symm.injective.ne hij
      obtain ⟨u, v, huv, hu, hv⟩ := hex_edge (e0.symm i) (e0.symm j) hne
      refine ⟨⟨s(u, v), (mem_edgeSet _).mpr huv⟩, Subtype.ext ?_⟩
      change s(e0 (Quotient.mk p u), e0 (Quotient.mk p v)) = s(i, j)
      rw [hu, hv, e0.apply_symm_apply, e0.apply_symm_apply]
  have hcard : (⊤ : SimpleGraph (Fin (blocks p))).edgeSet.ncard ≤ G.edgeSet.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    have : Fintype G.edgeSet := Fintype.ofFinite _
    have : Fintype (⊤ : SimpleGraph (Fin (blocks p))).edgeSet := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_surjective φ hφ_surj
  calc
    a.choose 2 ≤ (blocks p).choose 2 := Nat.choose_le_choose 2 ha_le
    _ = (⊤ : SimpleGraph (Fin (blocks p))).edgeSet.ncard := choose_two_eq_top_edge_card (blocks p)
    _ ≤ G.edgeSet.ncard := hcard

/-- The join `H₁ ∨ H₂` of two finite simple graphs, placing all edges between the two sides. -/
def graphJoin {r₁ r₂ : ℕ} (H₁ : SimpleGraph (Fin r₁)) (H₂ : SimpleGraph (Fin r₂)) :
    SimpleGraph (Fin (r₁ + r₂)) where
  Adj u v :=
    match finSumFinEquiv.symm u, finSumFinEquiv.symm v with
    | .inl x, .inl y => H₁.Adj x y
    | .inr x, .inr y => H₂.Adj x y
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
  symm := ⟨by
    intro u v h
    cases hu : finSumFinEquiv.symm u <;> cases hv : finSumFinEquiv.symm v <;>
      simp only [hu, hv] at h ⊢
    · exact h.symm
    · exact h.symm⟩
  loopless := ⟨by
    intro u h
    cases hu : finSumFinEquiv.symm u <;> simp only [hu] at h
    · exact h.ne rfl
    · exact h.ne rfl⟩

lemma graphJoin_adj_left_left {r₁ r₂ : ℕ}
    (H₁ : SimpleGraph (Fin r₁)) (H₂ : SimpleGraph (Fin r₂)) (x y : Fin r₁) :
    (graphJoin H₁ H₂).Adj (Fin.castAdd r₂ x) (Fin.castAdd r₂ y) ↔ H₁.Adj x y := by
  dsimp only [graphJoin]
  simp only [finSumFinEquiv_symm_apply_castAdd]

lemma graphJoin_adj_right_right {r₁ r₂ : ℕ}
    (H₁ : SimpleGraph (Fin r₁)) (H₂ : SimpleGraph (Fin r₂)) (x y : Fin r₂) :
    (graphJoin H₁ H₂).Adj (Fin.natAdd r₁ x) (Fin.natAdd r₁ y) ↔ H₂.Adj x y := by
  dsimp only [graphJoin]
  simp only [finSumFinEquiv_symm_apply_natAdd]

lemma graphJoin_adj_left_right {r₁ r₂ : ℕ}
    (H₁ : SimpleGraph (Fin r₁)) (H₂ : SimpleGraph (Fin r₂)) (x : Fin r₁) (y : Fin r₂) :
    (graphJoin H₁ H₂).Adj (Fin.castAdd r₂ x) (Fin.natAdd r₁ y) := by
  dsimp only [graphJoin]
  simp only [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]

lemma graphJoin_atLeast {r₁ r₂ a₁ a₂ : ℕ}
    (H₁ : SimpleGraph (Fin r₁)) (H₂ : SimpleGraph (Fin r₂))
    (h₁ : AtLeast H₁ a₁) (h₂ : AtLeast H₂ a₂) :
    AtLeast (graphJoin H₁ H₂) (a₁ + a₂) := by
  intro V hV c hc
  let V₁ := {v : V // ∃ x : Fin r₁, c (Fin.castAdd r₂ x) = v}
  let V₂ := {v : V // ∃ y : Fin r₂, c (Fin.natAdd r₁ y) = v}
  let c₁ : Fin r₁ → V₁ := fun x => ⟨c (Fin.castAdd r₂ x), ⟨x, rfl⟩⟩
  let c₂ : Fin r₂ → V₂ := fun y => ⟨c (Fin.natAdd r₁ y), ⟨y, rfl⟩⟩
  have hle₁ : a₁ ≤ Fintype.card V₁ :=
    h₁ V₁ c₁ (fun x y hxy he =>
      hc _ _ ((graphJoin_adj_left_left H₁ H₂ x y).mpr hxy) (congrArg Subtype.val he))
  have hle₂ : a₂ ≤ Fintype.card V₂ :=
    h₂ V₂ c₂ (fun x y hxy he =>
      hc _ _ ((graphJoin_adj_right_right H₁ H₂ x y).mpr hxy) (congrArg Subtype.val he))
  let f : V₁ ⊕ V₂ → V := Sum.elim Subtype.val Subtype.val
  have hfinj : Function.Injective f := by
    rintro (⟨v₁, x, rfl⟩ | ⟨v₁, y, rfl⟩) (⟨v₂, x', hx'⟩ | ⟨v₂, y', hy'⟩) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exfalso
      have heq : c (Fin.castAdd r₂ x) = c (Fin.natAdd r₁ y') := h.trans hy'.symm
      exact hc _ _ (graphJoin_adj_left_right H₁ H₂ x y') heq
    · exfalso
      have heq : c (Fin.castAdd r₂ x') = c (Fin.natAdd r₁ y) := hx'.trans h.symm
      exact hc _ _ (graphJoin_adj_left_right H₁ H₂ x' y) heq
    · exact congrArg Sum.inr (Subtype.ext h)
  have hsum_le : Fintype.card V₁ + Fintype.card V₂ ≤ Fintype.card V := by
    simpa only [Fintype.card_sum] using Fintype.card_le_of_injective f hfinj
  omega

@[instance_reducible]
def combinePart {r₁ r₂ : ℕ} (p₁ : Partition r₁) (p₂ : Partition r₂) : Partition (r₁ + r₂) where
  r u v :=
    match finSumFinEquiv.symm u, finSumFinEquiv.symm v with
    | .inl x, .inl y => p₁.r x y
    | .inr x, .inr y => p₂.r x y
    | _, _ => False
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro u; cases finSumFinEquiv.symm u <;> simp
    · intro u v h
      cases hu : finSumFinEquiv.symm u <;> cases hv : finSumFinEquiv.symm v <;>
        simp only [hu, hv] at h ⊢
      · exact p₁.symm h
      · exact p₂.symm h
    · intro u v w h1 h2
      cases hu : finSumFinEquiv.symm u <;> cases hv : finSumFinEquiv.symm v <;>
        cases hw : finSumFinEquiv.symm w <;> simp only [hu, hv, hw] at h1 h2 ⊢
      · exact p₁.trans h1 h2
      · exact p₂.trans h1 h2

lemma combinePart_left_left {r₁ r₂ : ℕ} (p₁ : Partition r₁) (p₂ : Partition r₂) (x y : Fin r₁) :
    (combinePart p₁ p₂).r (Fin.castAdd r₂ x) (Fin.castAdd r₂ y) ↔ p₁.r x y := by
  change (match finSumFinEquiv.symm (Fin.castAdd r₂ x), finSumFinEquiv.symm (Fin.castAdd r₂ y) with
    | .inl x, .inl y => p₁.r x y | .inr x, .inr y => p₂.r x y | _, _ => False) ↔ p₁.r x y
  simp only [finSumFinEquiv_symm_apply_castAdd]

lemma combinePart_right_right {r₁ r₂ : ℕ} (p₁ : Partition r₁) (p₂ : Partition r₂) (x y : Fin r₂) :
    (combinePart p₁ p₂).r (Fin.natAdd r₁ x) (Fin.natAdd r₁ y) ↔ p₂.r x y := by
  change (match finSumFinEquiv.symm (Fin.natAdd r₁ x), finSumFinEquiv.symm (Fin.natAdd r₁ y) with
    | .inl x, .inl y => p₁.r x y | .inr x, .inr y => p₂.r x y | _, _ => False) ↔ p₂.r x y
  simp only [finSumFinEquiv_symm_apply_natAdd]

lemma combinePart_left_right {r₁ r₂ : ℕ} (p₁ : Partition r₁) (p₂ : Partition r₂)
    (x : Fin r₁) (y : Fin r₂) :
    ¬ (combinePart p₁ p₂).r (Fin.castAdd r₂ x) (Fin.natAdd r₁ y) := by
  change ¬ (match finSumFinEquiv.symm (Fin.castAdd r₂ x), finSumFinEquiv.symm (Fin.natAdd r₁ y) with
    | .inl x, .inl y => p₁.r x y | .inr x, .inr y => p₂.r x y | _, _ => False)
  simp only [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, not_false_eq_true]

lemma combinePart_blocks {r₁ r₂ : ℕ} (p₁ : Partition r₁) (p₂ : Partition r₂) :
    blocks (combinePart p₁ p₂) = blocks p₁ + blocks p₂ := by
  let : Fintype (Quotient p₁) := Fintype.ofFinite _
  let : Fintype (Quotient p₂) := Fintype.ofFinite _
  let : Fintype (Quotient (combinePart p₁ p₂)) := Fintype.ofFinite _
  let g : Quotient p₁ ⊕ Quotient p₂ → Quotient (combinePart p₁ p₂) :=
    Sum.elim
      (Quotient.lift (fun x => Quotient.mk _ (Fin.castAdd r₂ x))
        (fun x y h => Quotient.sound ((combinePart_left_left p₁ p₂ x y).mpr h)))
      (Quotient.lift (fun y => Quotient.mk _ (Fin.natAdd r₁ y))
        (fun x y h => Quotient.sound ((combinePart_right_right p₁ p₂ x y).mpr h)))
  have hbij : Function.Bijective g := by
    constructor
    · rintro (a | a) (b | b) hab
      · obtain ⟨x, rfl⟩ := Quotient.mk_surjective a
        obtain ⟨y, rfl⟩ := Quotient.mk_surjective b
        exact congrArg Sum.inl (Quotient.sound ((combinePart_left_left p₁ p₂ x y).mp (Quotient.exact hab)))
      · obtain ⟨x, rfl⟩ := Quotient.mk_surjective a
        obtain ⟨y, rfl⟩ := Quotient.mk_surjective b
        exact (combinePart_left_right p₁ p₂ x y (Quotient.exact hab)).elim
      · obtain ⟨y, rfl⟩ := Quotient.mk_surjective a
        obtain ⟨x, rfl⟩ := Quotient.mk_surjective b
        exact (combinePart_left_right p₁ p₂ x y ((combinePart p₁ p₂).symm (Quotient.exact hab))).elim
      · obtain ⟨x, rfl⟩ := Quotient.mk_surjective a
        obtain ⟨y, rfl⟩ := Quotient.mk_surjective b
        exact congrArg Sum.inr (Quotient.sound ((combinePart_right_right p₁ p₂ x y).mp (Quotient.exact hab)))
    · intro z
      obtain ⟨u, rfl⟩ := Quotient.mk_surjective z
      obtain ⟨x | y, rfl⟩ := (finSumFinEquiv (m := r₁) (n := r₂)).surjective u
      · exact ⟨.inl (Quotient.mk p₁ x), rfl⟩
      · exact ⟨.inr (Quotient.mk p₂ y), rfl⟩
  unfold blocks
  rw [← Nat.card_congr (Equiv.ofBijective g hbij), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_sum]

/-- Proper `(a₁ + a₂)`-partition count of a graph join factors multiplicatively. -/
theorem properCount_join_general {r₁ r₂ a₁ a₂ : ℕ}
    (H₁ : SimpleGraph (Fin r₁)) (H₂ : SimpleGraph (Fin r₂))
    (h₁ : AtLeast H₁ a₁) (h₂ : AtLeast H₂ a₂) :
    properCount (graphJoin H₁ H₂) (a₁ + a₂) = properCount H₁ a₁ * properCount H₂ a₂ := by
  unfold properCount
  rw [← Set.ncard_prod]
  symm
  refine Set.ncard_congr
    (fun (z : Partition r₁ × Partition r₂) _ => combinePart z.1 z.2) ?_ ?_ ?_
  · rintro ⟨p₁, p₂⟩ ⟨⟨hb₁, hi₁⟩, ⟨hb₂, hi₂⟩⟩
    refine ⟨by rw [combinePart_blocks, hb₁, hb₂], ?_⟩
    rw [internal_eq_zero_iff] at hi₁ hi₂ ⊢
    intro u v huv hrel
    obtain ⟨x | x, rfl⟩ := (finSumFinEquiv (m := r₁) (n := r₂)).surjective u <;>
    obtain ⟨y | y, rfl⟩ := (finSumFinEquiv (m := r₁) (n := r₂)).surjective v
    · exact hi₁ x y ((graphJoin_adj_left_left H₁ H₂ x y).mp huv)
        ((combinePart_left_left p₁ p₂ x y).mp hrel)
    · exact combinePart_left_right p₁ p₂ x y hrel
    · exact combinePart_left_right p₁ p₂ y x ((combinePart p₁ p₂).symm hrel)
    · exact hi₂ x y ((graphJoin_adj_right_right H₁ H₂ x y).mp huv)
        ((combinePart_right_right p₁ p₂ x y).mp hrel)
  · rintro ⟨p₁, p₂⟩ ⟨q₁, q₂⟩ _ _ he
    apply Prod.ext
    · apply Setoid.ext; intro x y
      have hxy := Setoid.ext_iff.mp he (Fin.castAdd r₂ x) (Fin.castAdd r₂ y)
      rwa [combinePart_left_left, combinePart_left_left] at hxy
    · apply Setoid.ext; intro x y
      have hxy := Setoid.ext_iff.mp he (Fin.natAdd r₁ x) (Fin.natAdd r₁ y)
      rwa [combinePart_right_right, combinePart_right_right] at hxy
  · intro q ⟨hqb, hqi⟩
    have hqi' := (internal_eq_zero_iff _ _).mp hqi
    let p₁ : Partition r₁ :=
      { r := fun x y => q.r (Fin.castAdd r₂ x) (Fin.castAdd r₂ y)
        iseqv := ⟨fun _ => q.refl _, fun h => q.symm h, fun h1 h2 => q.trans h1 h2⟩ }
    let p₂ : Partition r₂ :=
      { r := fun x y => q.r (Fin.natAdd r₁ x) (Fin.natAdd r₁ y)
        iseqv := ⟨fun _ => q.refl _, fun h => q.symm h, fun h1 h2 => q.trans h1 h2⟩ }
    have hi₁ : internal H₁ p₁ = 0 := by
      rw [internal_eq_zero_iff]
      intro x y hxy hrel
      exact hqi' _ _ ((graphJoin_adj_left_left H₁ H₂ x y).mpr hxy) hrel
    have hi₂ : internal H₂ p₂ = 0 := by
      rw [internal_eq_zero_iff]
      intro x y hxy hrel
      exact hqi' _ _ ((graphJoin_adj_right_right H₁ H₂ x y).mpr hxy) hrel
    have heq : combinePart p₁ p₂ = q := by
      apply Setoid.ext
      intro u v
      obtain ⟨x | x, rfl⟩ := (finSumFinEquiv (m := r₁) (n := r₂)).surjective u <;>
      obtain ⟨y | y, rfl⟩ := (finSumFinEquiv (m := r₁) (n := r₂)).surjective v
      · exact combinePart_left_left p₁ p₂ x y
      · refine ⟨fun h => (combinePart_left_right p₁ p₂ x y h).elim, fun h => ?_⟩
        exact (hqi' _ _ (graphJoin_adj_left_right H₁ H₂ x y) h).elim
      · refine ⟨fun h => (combinePart_left_right p₁ p₂ y x ((combinePart p₁ p₂).symm h)).elim,
          fun h => ?_⟩
        exact (hqi' _ _ (graphJoin_adj_left_right H₁ H₂ y x) (q.symm h)).elim
      · exact combinePart_right_right p₁ p₂ x y
    have hsum : blocks p₁ + blocks p₂ = a₁ + a₂ := by
      rw [← combinePart_blocks, heq, hqb]
    have hge₁ : a₁ ≤ blocks p₁ := by
      have hb := budget h₁ p₁; rw [hi₁, add_zero] at hb; exact hb
    have hge₂ : a₂ ≤ blocks p₂ := by
      have hb := budget h₂ p₂; rw [hi₂, add_zero] at hb; exact hb
    exact ⟨(p₁, p₂), ⟨⟨by dsimp only; omega, hi₁⟩, ⟨by dsimp only; omega, hi₂⟩⟩, heq⟩

/-- Master parity obstruction: any finite simple graph requiring at least `2^s` colors
(`s ≥ 2`) with an odd number of unlabeled proper `2^s`-colorings is not half-connected. -/
theorem odd_pow2_chromatic_not_half {n s : ℕ} (G : SimpleGraph (Fin n))
    (hs : 2 ≤ s) (hG : AtLeast G (2 ^ s)) (hodd : Odd (properCount G (2 ^ s))) :
    ¬ IsHalfConnected G := by
  intro hc
  let k := 2 ^ s - 1
  have hpow4 : 4 ≤ 2 ^ s :=
    le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hs)
  have hk : k + 1 = 2 ^ s := by omega
  have hn : 0 < n := atLeast_pos_order (by omega) hG
  have hpeak : k = cost k + s := cost_peak hk
  have hcost_le_k : cost k + 2 ≤ k := by omega
  have hchoose : cost k + 2 ≤ (2 ^ s).choose 2 := by
    rw [Nat.choose_two_right]
    have h1 : 2 * (cost k + 2) ≤ 2 * k := by omega
    have h2 : 4 * k ≤ 2 ^ s * k := Nat.mul_le_mul_right k hpow4
    change cost k + 2 ≤ (2 ^ s) * k / 2
    omega
  have hedge : cost k + 2 ≤ G.edgeSet.ncard :=
    hchoose.trans (atLeast_edges_ge_choose hG)
  have hdiv : 2 ^ (cost k + 1) ∣ connectingCount G := by
    have h2 : 2 ^ (cost k + 2) ∣ 2 * connectingCount G := by
      rw [hc]
      exact Nat.pow_dvd_pow 2 hedge
    rwa [pow_succ' 2 (cost k + 1), Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at h2
  have hGk : AtLeast G (k + 1) := hk.symm ▸ hG
  have h2p : 2 ∣ properCount G (k + 1) :=
    (more_bit (⟨0, hn⟩ : Fin n) (by omega) hk hGk).mp hdiv
  rw [hk] at h2p
  rw [Nat.odd_iff] at hodd
  omega

/-- Every uniquely `2^s`-colorable graph (`s ≥ 2`) with `χ(G) ≥ 2^s` is not half-connected. -/
theorem unique_pow2_colorable_not_half {n s : ℕ} (G : SimpleGraph (Fin n))
    (hs : 2 ≤ s) (hG : AtLeast G (2 ^ s)) (huniq : properCount G (2 ^ s) = 1) :
    ¬ IsHalfConnected G :=
  odd_pow2_chromatic_not_half G hs hG (by rw [huniq]; exact ⟨0, rfl⟩)

/-- Any join of two graphs with `χ(H₁) ≥ a₁`, `χ(H₂) ≥ a₂`, `a₁ + a₂ = 2^s` (`s ≥ 2`),
and odd proper partition counts is not half-connected. -/
theorem odd_join_pair_not_half {r₁ r₂ a₁ a₂ s : ℕ}
    (H₁ : SimpleGraph (Fin r₁)) (H₂ : SimpleGraph (Fin r₂))
    (hs : 2 ≤ s) (ha : a₁ + a₂ = 2 ^ s)
    (h₁ : AtLeast H₁ a₁) (h₂ : AtLeast H₂ a₂)
    (ho₁ : Odd (properCount H₁ a₁)) (ho₂ : Odd (properCount H₂ a₂)) :
    ¬ IsHalfConnected (graphJoin H₁ H₂) := by
  have hG : AtLeast (graphJoin H₁ H₂) (2 ^ s) := ha ▸ graphJoin_atLeast H₁ H₂ h₁ h₂
  have ho : Odd (properCount (graphJoin H₁ H₂) (2 ^ s)) := by
    rw [← ha, properCount_join_general H₁ H₂ h₁ h₂]
    exact ho₁.mul ho₂
  exact odd_pow2_chromatic_not_half (graphJoin H₁ H₂) hs hG ho

/-- Complete multipartite graph defined by a surjective part assignment `part : Fin n → Fin a`. -/
def completeMultipartiteOfPart {n a : ℕ} (part : Fin n → Fin a) : SimpleGraph (Fin n) where
  Adj u v := part u ≠ part v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

lemma completeMultipartite_of_surj_not_half {n s : ℕ} (part : Fin n → Fin (2 ^ s))
    (hs : 2 ≤ s) (hsurj : Function.Surjective part) :
    ¬ IsHalfConnected (completeMultipartiteOfPart part) := by
  let G := completeMultipartiteOfPart part
  let sec : Fin (2 ^ s) → Fin n := fun i => (hsurj i).choose
  have hsec : ∀ i, part (sec i) = i := fun i => (hsurj i).choose_spec
  have hG : AtLeast G (2 ^ s) :=
    clique_atLeast sec (fun i j hij => by
      show part (sec i) ≠ part (sec j)
      rwa [hsec i, hsec j])
  have huniq : properCount G (2 ^ s) = 1 := by
    unfold properCount
    have he : {p : Partition n | blocks p = 2 ^ s ∧ internal G p = 0} = {Setoid.ker part} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hpb, hpi⟩
        have hpi' := (internal_eq_zero_iff G p).mp hpi
        let : Fintype (Quotient p) := Fintype.ofFinite _
        let f : Fin (2 ^ s) → Quotient p := fun i => Quotient.mk p (sec i)
        have hfinj : Function.Injective f := by
          intro i j hij
          by_contra hne
          exact hpi' (sec i) (sec j) (by show part (sec i) ≠ part (sec j); rwa [hsec i, hsec j])
            (Quotient.exact hij)
        have hcard : Fintype.card (Fin (2 ^ s)) = Fintype.card (Quotient p) := by
          rw [Fintype.card_fin]; unfold blocks at hpb; rw [Nat.card_eq_fintype_card] at hpb
          exact hpb.symm
        have hfsurj : Function.Surjective f :=
          ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard⟩).2
        have hrel_sec (u : Fin n) : p.r u (sec (part u)) := by
          obtain ⟨i, hi⟩ := hfsurj (Quotient.mk p u)
          have hru : p.r (sec i) u := Quotient.exact hi
          have hieq : i = part u := by
            by_contra hne
            exact hpi' (sec i) u (by show part (sec i) ≠ part u; rwa [hsec i]) hru
          subst hieq
          exact p.symm hru
        apply Setoid.ext
        intro u v
        change p.r u v ↔ part u = part v
        constructor
        · intro huv
          by_contra hne
          exact hpi' u v hne huv
        · intro h
          exact p.trans (hrel_sec u) (h ▸ p.symm (hrel_sec v))
      · rintro rfl
        exact ⟨blocks_of_surj _ part rfl hsurj,
          (internal_eq_zero_iff G _).mpr (fun _ _ hne heq => hne heq)⟩
    rw [he, Set.ncard_singleton]
  exact unique_pow2_colorable_not_half G hs hG huniq

/-- Complete multipartite graph with part sizes `f : Fin a → ℕ`. -/
noncomputable def completeMultipartite {a : ℕ} (f : Fin a → ℕ) : SimpleGraph (Fin (∑ i, f i)) :=
  let e := (Fintype.equivFinOfCardEq
    (by simp : Fintype.card (Σ i : Fin a, Fin (f i)) = ∑ i, f i)).symm
  completeMultipartiteOfPart (fun u => (e u).1)

/-- Every complete `2^s`-partite graph (`s ≥ 2`) with nonempty parts is not half-connected. -/
theorem complete_multipartite_pow2_not_half {s : ℕ} (f : Fin (2 ^ s) → ℕ)
    (hs : 2 ≤ s) (hf : ∀ i, 0 < f i) :
    ¬ IsHalfConnected (completeMultipartite f) := by
  let e := (Fintype.equivFinOfCardEq
    (by simp : Fintype.card (Σ i : Fin (2 ^ s), Fin (f i)) = ∑ i, f i)).symm
  refine completeMultipartite_of_surj_not_half (fun u => (e u).1) hs ?_
  intro i
  refine ⟨e.symm ⟨i, ⟨0, hf i⟩⟩, ?_⟩
  simp only [e.apply_symm_apply]

/-- `K_{2^s - 3} ∨ C_{2t+1}` is not half-connected for all `s ≥ 3` and `t ≥ 1`. -/
theorem complete_join_oddCycle_not_half {s t : ℕ} (hs : 3 ≤ s) (ht : 1 ≤ t) :
    ¬ IsHalfConnected (graphJoin (⊤ : SimpleGraph (Fin (2 ^ s - 3))) (oddCycle t)) := by
  have hpow : 8 ≤ 2 ^ s :=
    le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hs)
  have hs2 : 2 ≤ s := by omega
  refine odd_join_pair_not_half (⊤ : SimpleGraph (Fin (2 ^ s - 3))) (oddCycle t)
    hs2 (by omega)
    (clique_atLeast id (fun _ _ h => h))
    (oddCycle_atLeast t ht) ?_ ?_
  · rw [top_properCount]; exact ⟨0, rfl⟩
  · rw [oddCycle_properCount t ht]
    exact pathDiff_odd (2 * t + 1) (by omega)

/-- `K_{2^s - 6} ∨ C_{2t+1} ∨ C_{2u+1}` is not half-connected for all `s ≥ 3` and `t, u ≥ 1`. -/
theorem complete_join_two_oddCycles_not_half {s t u : ℕ}
    (hs : 3 ≤ s) (ht : 1 ≤ t) (hu : 1 ≤ u) :
    ¬ IsHalfConnected (graphJoin (⊤ : SimpleGraph (Fin (2 ^ s - 6)))
      (graphJoin (oddCycle t) (oddCycle u))) := by
  have hpow : 8 ≤ 2 ^ s :=
    le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hs)
  have hc₁ : AtLeast (oddCycle t) 3 := oddCycle_atLeast t ht
  have hc₂ : AtLeast (oddCycle u) 3 := oddCycle_atLeast u hu
  have ho₁ : Odd (properCount (oddCycle t) 3) := by
    rw [oddCycle_properCount t ht]; exact pathDiff_odd (2 * t + 1) (by omega)
  have ho₂ : Odd (properCount (oddCycle u) 3) := by
    rw [oddCycle_properCount u hu]; exact pathDiff_odd (2 * u + 1) (by omega)
  have hpair_atLeast : AtLeast (graphJoin (oddCycle t) (oddCycle u)) 6 :=
    graphJoin_atLeast (oddCycle t) (oddCycle u) hc₁ hc₂
  have hpair_odd : Odd (properCount (graphJoin (oddCycle t) (oddCycle u)) 6) := by
    rw [show (6 : ℕ) = 3 + 3 by decide,
      properCount_join_general (oddCycle t) (oddCycle u) hc₁ hc₂]
    exact ho₁.mul ho₂
  have hs2 : 2 ≤ s := by omega
  exact odd_join_pair_not_half (⊤ : SimpleGraph (Fin (2 ^ s - 6)))
    (graphJoin (oddCycle t) (oddCycle u))
    hs2 (by omega)
    (clique_atLeast id (fun _ _ h => h))
    hpair_atLeast
    (by rw [top_properCount]; exact ⟨0, rfl⟩)
    hpair_odd

#print axioms atLeast_edges_ge_choose
#print axioms graphJoin_atLeast
#print axioms properCount_join_general
#print axioms odd_pow2_chromatic_not_half
#print axioms unique_pow2_colorable_not_half
#print axioms odd_join_pair_not_half
#print axioms complete_multipartite_pow2_not_half
#print axioms complete_join_oddCycle_not_half
#print axioms complete_join_two_oddCycles_not_half
end OMA.S_half_connected_spanning_subgraphs.ChromaticJoin
