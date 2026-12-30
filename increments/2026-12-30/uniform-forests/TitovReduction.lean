import GraphFour

/-!
# Titov #1032 / Schubr Theorem 2: Full `SimpleGraph` negative-correlation theorem

Completes the end-to-end formalization from real stability of the spanning-forest
partition polynomial (`StablePoly` → `ForestStable` → `ForestPoly` → `ThreeTerminal` →
`ForestTheorem` → `ThreeTermMain` → `SeparatedFour` → `GraphFour` → `TitovReduction`):

- `partVec E t`: weighted spanning-forest partition vector of `E` in `Part4` at 4
  distinct terminals `t : Fin 4 → V`.
- `partVec_append_glued`: `partVec (E₁ ++ E₂) t = Part4.mul (partVec E₁ t) (partVec E₂ t)`
  for edge-disjoint graphs meeting only at `t 0, t 1, t 2, t 3`.
- `GoodPiece_of_graph_tri_*`, `partVec_private_join_eq`: exact normalizations of all
  four 3-terminal orientations, side pieces, and `(0,1,h)+(2,3,h)` private-vertex joins.
- `Delta_partVec_nonneg_of_decomp`: `0 ≤ Part4.Delta (partVec E t)` for any finite
  parallel mixture of those pieces.
- `Delta_partVec_eq_forest`: equivalence with
  `w(all) * w(all ∪ {t0t1, t2t3}) ≤ w(all ∪ {t0t1}) * w(all ∪ {t2t3})`.
- `titov1032_neg_corr`: direct theorem on `SimpleGraph` forest counts `Z P B` for any
  forced forest `P` separating `e = {a, b}` and `f = {c, d}` whose contracted graph
  `G/P` restricted to `B` admits a `TitovDecomp`!

Prepared by Liuning Peng (@Magicalliuning) with Antigravity.
-/

namespace ForestStability

open SimpleGraph

section PartVec
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Weighted spanning-forest partition vector of edge list `E` at terminals `t : Fin 4 → V`. -/
noncomputable def partVec (E : List (WEdge V)) (t : Fin 4 → V) : Part4 := by
  classical
  exact Part4.sumA Finset.univ fun F : Finset (Fin E.length) =>
    if (fromEdgeSet (edgeSub E F)).IsAcyclic then
      Part4.smul (edgeWeight E F) (p4OfGraph (fromEdgeSet (edgeSub E F)) t).toPart4
    else Part4.zero

lemma partVec_nil_inj (t : Fin 4 → V) (ht : Function.Injective t) :
    partVec ([] : List (WEdge V)) t = Part4.one := by
  classical
  unfold partVec
  have h0 : p4OfGraph (fromEdgeSet (edgeSub ([] : List (WEdge V)) (∅ : Finset (Fin 0)))) t = P4.c1 := by
    apply P4.eq_of_rel_eq; intro i j
    have hempty : edgeSub ([] : List (WEdge V)) (∅ : Finset (Fin 0)) = ∅ := by ext x; simp [edgeSub]
    rw [hempty, fromEdgeSet_empty]
    apply Bool.eq_iff_iff.mpr
    rw [p4OfGraph_rel]
    have hbot : ∀ a b : V, (⊥ : SimpleGraph V).Reachable a b ↔ a = b := by
      intro a b; constructor
      · intro ⟨w⟩; cases w with | nil => rfl | cons h _ => exact ((SimpleGraph.bot_adj _ _).mp h).elim
      · intro h; subst h; exact .rfl
    rw [hbot, ht.eq_iff]
    fin_cases i <;> fin_cases j <;> simp [P4.rel]
  have hac0 : (fromEdgeSet (edgeSub ([] : List (WEdge V)) (∅ : Finset (Fin 0)))).IsAcyclic := by
    have hempty : edgeSub ([] : List (WEdge V)) (∅ : Finset (Fin 0)) = ∅ := by ext x; simp [edgeSub]
    rw [hempty, fromEdgeSet_empty]; exact isAcyclic_bot
  ext <;>
    (dsimp [Part4.sumA]; rw [Finset.sum_eq_single (∅ : Finset (Fin 0))]
     · simp [hac0, h0, P4.toPart4, Part4.smul, Part4.one, edgeWeight]
     · intro F _ hF; exact (hF (Subsingleton.elim _ _)).elim
     · intro h; exact (h (Finset.mem_univ _)).elim)

private lemma cleanW_toFinset_card {E : List (WEdge V)} (hc : cleanW E)
    (F : Finset (Fin E.length)) :
    let eEmb : Fin E.length ↪ Sym2 V :=
      ⟨fun i => s((E.get i).1, (E.get i).2.1), fun _ _ h => cleanW_inj E hc h⟩
    ((F.map eEmb : Finset (Sym2 V)) : Set (Sym2 V)) = edgeSub E F :=
  cleanW_edgeSub_finset E hc F

/-- Gluing theorem for weighted simple edge lists:
    `partVec (E₁ ++ E₂) t = Part4.mul (partVec E₁ t) (partVec E₂ t)` when `E₁ ++ E₂`
    is `cleanW` and `E₁, E₂` meet only at `t 0, t 1, t 2, t 3`. -/
theorem partVec_append_glued (E₁ E₂ : List (WEdge V)) (S₁ S₂ : Finset V) (t : Fin 4 → V)
    (ht : Function.Injective t)
    (hc : cleanW (E₁ ++ E₂))
    (hS12 : Disjoint S₁ S₂)
    (hS1T : ∀ i : Fin 4, t i ∉ S₁) (hS2T : ∀ i : Fin 4, t i ∉ S₂)
    (hsupp₁ : ∀ e ∈ E₁, e.1 ∈ S₁ ∨ ∃ i, e.1 = t i)
    (hsupp₁' : ∀ e ∈ E₁, e.2.1 ∈ S₁ ∨ ∃ i, e.2.1 = t i)
    (hsupp₂ : ∀ e ∈ E₂, e.1 ∈ S₂ ∨ ∃ i, e.1 = t i)
    (hsupp₂' : ∀ e ∈ E₂, e.2.1 ∈ S₂ ∨ ∃ i, e.2.1 = t i) :
    partVec (E₁ ++ E₂) t = Part4.mul (partVec E₁ t) (partVec E₂ t) := by
  classical
  let E := E₁ ++ E₂
  have hlen : E.length = E₁.length + E₂.length := List.length_append
  let emb1 : Fin E₁.length ↪ Fin E.length :=
    ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let emb2 : Fin E₂.length ↪ Fin E.length :=
    ⟨fun j => ⟨E₁.length + j.val, by omega⟩, fun a b h => Fin.ext (by
      have := congrArg Fin.val h; simp at this; omega)⟩
  have hget1 (i : Fin E₁.length) : E.get (emb1 i) = E₁.get i := by
    change (E₁ ++ E₂)[i.val]'(by rw [List.length_append]; omega) = E₁[i.val]'i.isLt
    exact List.getElem_append_left i.isLt
  have hget2 (j : Fin E₂.length) : E.get (emb2 j) = E₂.get j := by
    change (E₁ ++ E₂)[E₁.length + j.val]'(by rw [List.length_append]; omega) = E₂[j.val]'j.isLt
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    congr 1; omega
  have hsplit_idx (F : Finset (Fin E.length)) :
      ∃ (F₁ : Finset (Fin E₁.length)) (F₂ : Finset (Fin E₂.length)),
        F = F₁.map emb1 ∪ F₂.map emb2 := by
    refine ⟨Finset.univ.filter fun i => emb1 i ∈ F, Finset.univ.filter fun j => emb2 j ∈ F, ?_⟩
    ext k; simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hk
      by_cases hlt : k.val < E₁.length
      · left
        have heq1 : emb1 ⟨k.val, hlt⟩ = k := Fin.ext rfl
        exact ⟨⟨k.val, hlt⟩, by rwa [heq1], heq1⟩
      · right
        have hj : k.val - E₁.length < E₂.length :=
          Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt) (hlen ▸ k.isLt)
        have heq2 : emb2 ⟨k.val - E₁.length, hj⟩ = k := Fin.ext (by
          change E₁.length + (k.val - E₁.length) = k.val; omega)
        exact ⟨⟨k.val - E₁.length, hj⟩, by rwa [heq2], heq2⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) <;> assumption
  have hdj_idx (F₁ : Finset (Fin E₁.length)) (F₂ : Finset (Fin E₂.length)) :
      Disjoint (F₁.map emb1) (F₂.map emb2) := by
    refine Finset.disjoint_left.mpr fun k h1 h2 => ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h1
    obtain ⟨j, _, heq⟩ := Finset.mem_map.mp h2
    have hval : E₁.length + j.val = i.val := congrArg Fin.val heq
    have := i.isLt; omega
  have hwt_union (F₁ : Finset (Fin E₁.length)) (F₂ : Finset (Fin E₂.length)) :
      edgeWeight E (F₁.map emb1 ∪ F₂.map emb2) = edgeWeight E₁ F₁ * edgeWeight E₂ F₂ := by
    unfold edgeWeight
    rw [Finset.prod_union (hdj_idx F₁ F₂), Finset.prod_map, Finset.prod_map]
    congr 1
    · exact Finset.prod_congr rfl fun i _ => by rw [hget1]
    · exact Finset.prod_congr rfl fun j _ => by rw [hget2]
  let eEmb : Fin E.length ↪ Sym2 V :=
    ⟨fun i => s((E.get i).1, (E.get i).2.1), fun _ _ h => cleanW_inj E hc h⟩
  have hmul_sum (f : Finset (Fin E₁.length) → Part4) (g : Finset (Fin E₂.length) → Part4) :
      Part4.mul (Part4.sumA Finset.univ f) (Part4.sumA Finset.univ g) =
      Part4.sumA (Finset.univ ×ˢ Finset.univ) fun p => Part4.mul (f p.1) (g p.2) := by
    have hprod (a : Finset (Fin E₁.length) → ℝ) (b : Finset (Fin E₂.length) → ℝ) :
        (∑ i : Finset (Fin E₁.length), a i) * (∑ j : Finset (Fin E₂.length), b j) =
        ∑ p : Finset (Fin E₁.length) × Finset (Fin E₂.length), a p.1 * b p.2 := by
      rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    ext <;> dsimp [Part4.mul, Part4.sumA] <;>
      simp only [← Finset.sum_add_distrib, hprod]
  have hsum_eq :
      partVec E t =
      Part4.sumA (Finset.univ ×ˢ Finset.univ) fun p : Finset (Fin E₁.length) × Finset (Fin E₂.length) =>
        Part4.mul
          (if (fromEdgeSet (edgeSub E₁ p.1)).IsAcyclic then
            Part4.smul (edgeWeight E₁ p.1) (p4OfGraph (fromEdgeSet (edgeSub E₁ p.1)) t).toPart4
           else Part4.zero)
          (if (fromEdgeSet (edgeSub E₂ p.2)).IsAcyclic then
            Part4.smul (edgeWeight E₂ p.2) (p4OfGraph (fromEdgeSet (edgeSub E₂ p.2)) t).toPart4
           else Part4.zero) := by
    have hbij_term (p : Finset (Fin E₁.length) × Finset (Fin E₂.length)) :
        let F := p.1.map emb1 ∪ p.2.map emb2
        (if (fromEdgeSet (edgeSub E F)).IsAcyclic then
          Part4.smul (edgeWeight E F) (p4OfGraph (fromEdgeSet (edgeSub E F)) t).toPart4
         else Part4.zero) =
        Part4.mul
          (if (fromEdgeSet (edgeSub E₁ p.1)).IsAcyclic then
            Part4.smul (edgeWeight E₁ p.1) (p4OfGraph (fromEdgeSet (edgeSub E₁ p.1)) t).toPart4
           else Part4.zero)
          (if (fromEdgeSet (edgeSub E₂ p.2)).IsAcyclic then
            Part4.smul (edgeWeight E₂ p.2) (p4OfGraph (fromEdgeSet (edgeSub E₂ p.2)) t).toPart4
           else Part4.zero) := by
      intro F
      let S1E : Finset (Sym2 V) := (p.1.map emb1).map eEmb
      let S2E : Finset (Sym2 V) := (p.2.map emb2).map eEmb
      have hS1_set : (S1E : Set (Sym2 V)) = edgeSub E₁ p.1 := by
        ext e; simp only [S1E, eEmb, Finset.mem_coe, Finset.mem_map, edgeSub, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, by change _ = s((E.get (emb1 i)).1, (E.get (emb1 i)).2.1); rw [hget1 i]⟩
        · rintro ⟨i, hi, rfl⟩; exact ⟨emb1 i, ⟨i, hi, rfl⟩, by change s((E.get (emb1 i)).1, (E.get (emb1 i)).2.1) = _; rw [hget1 i]⟩
      have hS2_set : (S2E : Set (Sym2 V)) = edgeSub E₂ p.2 := by
        ext e; simp only [S2E, eEmb, Finset.mem_coe, Finset.mem_map, edgeSub, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩; exact ⟨j, hj, by change _ = s((E.get (emb2 j)).1, (E.get (emb2 j)).2.1); rw [hget2 j]⟩
        · rintro ⟨j, hj, rfl⟩; exact ⟨emb2 j, ⟨j, hj, rfl⟩, by change s((E.get (emb2 j)).1, (E.get (emb2 j)).2.1) = _; rw [hget2 j]⟩
      have hU_set : ((S1E ∪ S2E : Finset (Sym2 V)) : Set (Sym2 V)) = edgeSub E F := by
        change (((p.1.map emb1).map eEmb ∪ (p.2.map emb2).map eEmb : Finset (Sym2 V)) : Set (Sym2 V)) = _
        rw [← Finset.map_union]
        exact cleanW_edgeSub_finset E hc F
      have hdjE : Disjoint S1E S2E :=
        (Finset.disjoint_map eEmb).mpr (hdj_idx p.1 p.2)
      have hloop₁ : ∀ e ∈ S1E, ¬ e.IsDiag := by
        intro e he; rw [← Finset.mem_coe, hS1_set] at he
        obtain ⟨i, _, rfl⟩ := he
        have hm : E₁.get i ∈ E := List.mem_append_left _ (List.get_mem E₁ i)
        simpa using hc.1 (E₁.get i) hm
      have hloop₂ : ∀ e ∈ S2E, ¬ e.IsDiag := by
        intro e he; rw [← Finset.mem_coe, hS2_set] at he
        obtain ⟨j, _, rfl⟩ := he
        have hm : E₂.get j ∈ E := List.mem_append_right _ (List.get_mem E₂ j)
        simpa using hc.1 (E₂.get j) hm
      have hs1 : ∀ e ∈ S1E, ∀ v ∈ e, v ∈ S₁ ∨ ∃ i, v = t i := by
        intro e he v hv; rw [← Finset.mem_coe, hS1_set] at he
        obtain ⟨i, _, rfl⟩ := he
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact hsupp₁ _ (List.get_mem E₁ i)
        · exact hsupp₁' _ (List.get_mem E₁ i)
      have hs2 : ∀ e ∈ S2E, ∀ v ∈ e, v ∈ S₂ ∨ ∃ i, v = t i := by
        intro e he v hv; rw [← Finset.mem_coe, hS2_set] at he
        obtain ⟨j, _, rfl⟩ := he
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact hsupp₂ _ (List.get_mem E₂ j)
        · exact hsupp₂' _ (List.get_mem E₂ j)
      have hsub1 : edgeSub E₁ p.1 ⊆ edgeSub E F := by
        rw [← hS1_set, ← hU_set]; exact Finset.coe_subset.mpr Finset.subset_union_left
      have hsub2 : edgeSub E₂ p.2 ⊆ edgeSub E F := by
        rw [← hS2_set, ← hU_set]; exact Finset.coe_subset.mpr Finset.subset_union_right
      by_cases ha1 : (fromEdgeSet (edgeSub E₁ p.1)).IsAcyclic
      · by_cases ha2 : (fromEdgeSet (edgeSub E₂ p.2)).IsAcyclic
        · rw [if_pos ha1, if_pos ha2]
          have hglue := basisPart_mul_glued S1E S2E S₁ S₂ t ht hloop₁ hloop₂
            (hS1_set.symm ▸ ha1) (hS2_set.symm ▸ ha2) hdjE hS12 hS1T hS2T hs1 hs2
          have hsmul_mul (a b : ℝ) (x y : Part4) :
              Part4.mul (Part4.smul a x) (Part4.smul b y) = Part4.smul (a * b) (Part4.mul x y) := by
            ext <;> dsimp [Part4.mul, Part4.smul] <;> ring
          rw [hsmul_mul, ← hwt_union]
          by_cases haF : (fromEdgeSet (edgeSub E F)).IsAcyclic
          · rw [if_pos haF]
            have h1 := hglue.1 (hU_set.symm ▸ haF)
            rw [hU_set, hS1_set, hS2_set] at h1
            rw [h1]
          · rw [if_neg haF]
            have h2 := hglue.2 (hU_set.symm ▸ haF)
            rw [hS1_set, hS2_set] at h2
            rw [h2]; ext <;> simp [Part4.smul, Part4.zero]
        · have hnaF : ¬ (fromEdgeSet (edgeSub E F)).IsAcyclic :=
            fun h => ha2 (h.anti (fromEdgeSet_mono hsub2))
          rw [if_neg hnaF, if_neg ha2]; ext <;> simp [Part4.mul, Part4.zero]
      · have hnaF : ¬ (fromEdgeSet (edgeSub E F)).IsAcyclic :=
          fun h => ha1 (h.anti (fromEdgeSet_mono hsub1))
        rw [if_neg hnaF, if_neg ha1]; ext <;> simp [Part4.mul, Part4.zero]
    have hbij_field (proj : Part4 → ℝ) (hproj_s : ∀ {α : Type} (s : Finset α) (f : α → Part4), proj (Part4.sumA s f) = ∑ i ∈ s, proj (f i)) :
        proj (partVec E t) =
        proj (Part4.sumA (Finset.univ ×ˢ Finset.univ) fun p : Finset (Fin E₁.length) × Finset (Fin E₂.length) =>
          Part4.mul
            (if (fromEdgeSet (edgeSub E₁ p.1)).IsAcyclic then
              Part4.smul (edgeWeight E₁ p.1) (p4OfGraph (fromEdgeSet (edgeSub E₁ p.1)) t).toPart4
             else Part4.zero)
            (if (fromEdgeSet (edgeSub E₂ p.2)).IsAcyclic then
              Part4.smul (edgeWeight E₂ p.2) (p4OfGraph (fromEdgeSet (edgeSub E₂ p.2)) t).toPart4
             else Part4.zero)) := by
      unfold partVec
      rw [hproj_s, hproj_s]
      symm
      refine Finset.sum_bij (fun p _ => p.1.map emb1 ∪ p.2.map emb2)
        (fun _ _ => Finset.mem_univ _)
        (fun p₁ _ p₂ _ heq => by
          apply Prod.ext
          · ext i
            have hi := Finset.ext_iff.mp heq (emb1 i)
            simp only [Finset.mem_union, Finset.mem_map] at hi
            have hnot2 (F₂ : Finset (Fin E₂.length)) : ¬ ∃ j ∈ F₂, emb2 j = emb1 i := by
              rintro ⟨j, _, hj⟩
              have hv : E₁.length + j.val = i.val := congrArg Fin.val hj
              have := i.isLt; omega
            simp only [hnot2, or_false] at hi
            constructor
            · intro h; obtain ⟨i', hi', h'⟩ := hi.mp ⟨i, h, rfl⟩; exact emb1.injective h' ▸ hi'
            · intro h; obtain ⟨i', hi', h'⟩ := hi.mpr ⟨i, h, rfl⟩; exact emb1.injective h' ▸ hi'
          · ext j
            have hj := Finset.ext_iff.mp heq (emb2 j)
            simp only [Finset.mem_union, Finset.mem_map] at hj
            have hnot1 (F₁ : Finset (Fin E₁.length)) : ¬ ∃ i ∈ F₁, emb1 i = emb2 j := by
              rintro ⟨i, _, hi⟩
              have hv : i.val = E₁.length + j.val := congrArg Fin.val hi
              have := i.isLt; omega
            simp only [hnot1, false_or] at hj
            constructor
            · intro h; obtain ⟨j', hj', h'⟩ := hj.mp ⟨j, h, rfl⟩; exact emb2.injective h' ▸ hj'
            · intro h; obtain ⟨j', hj', h'⟩ := hj.mpr ⟨j, h, rfl⟩; exact emb2.injective h' ▸ hj')
        (fun F _ => by
          obtain ⟨F₁, F₂, hF⟩ := hsplit_idx F
          exact ⟨(F₁, F₂), Finset.mem_univ _, hF.symm⟩)
        (fun p _ => (congrArg proj (hbij_term p)).symm)
    ext <;> exact hbij_field _ (fun _ _ => rfl)
  refine hsum_eq.trans (hmul_sum
    (fun F₁ => if (fromEdgeSet (edgeSub E₁ F₁)).IsAcyclic then
      Part4.smul (edgeWeight E₁ F₁) (p4OfGraph (fromEdgeSet (edgeSub E₁ F₁)) t).toPart4
     else Part4.zero)
    (fun F₂ => if (fromEdgeSet (edgeSub E₂ F₂)).IsAcyclic then
      Part4.smul (edgeWeight E₂ F₂) (p4OfGraph (fromEdgeSet (edgeSub E₂ F₂)) t).toPart4
     else Part4.zero)).symm

set_option maxHeartbeats 800000 in
/-- Exact equivalence between `0 ≤ Part4.Delta (partVec E t)` and the weighted
    negative-correlation inequality for `e = s(t 0, t 1)` and `f = s(t 2, t 3)`. -/
theorem Delta_partVec_eq_forest (E : List (WEdge V)) (t : Fin 4 → V)
    (ht : Function.Injective t) (hc : cleanW E)
    (hne_e : s(t 0, t 1) ∉ edgeSub E Finset.univ)
    (hne_f : s(t 2, t 3) ∉ edgeSub E Finset.univ) :
    let wQ (Q : Set (Sym2 V)) : ℝ :=
      ∑ F : Finset (Fin E.length),
        @ite ℝ ((fromEdgeSet (Q ∪ edgeSub E F)).IsAcyclic) (Classical.propDecidable _)
          (edgeWeight E F) 0
    Part4.Delta (partVec E t) =
      wQ {s(t 0, t 1)} * wQ {s(t 2, t 3)} -
      wQ ∅ * wQ {s(t 0, t 1), s(t 2, t 3)} := by
  classical
  intro wQ
  have hS (M : Part4) (pred : P4 → ℝ)
      (hpred : ∀ p : P4, Part4.S (Part4.mul M p.toPart4) = pred p) :
      Part4.S (Part4.mul M (partVec E t)) =
      ∑ F : Finset (Fin E.length),
        if (fromEdgeSet (edgeSub E F)).IsAcyclic then
          edgeWeight E F * pred (p4OfGraph (fromEdgeSet (edgeSub E F)) t)
        else 0 := by
    have hlin (s : Finset (Finset (Fin E.length))) (f : Finset (Fin E.length) → Part4) :
        Part4.S (Part4.mul M (Part4.sumA s f)) = ∑ F ∈ s, Part4.S (Part4.mul M (f F)) := by
      induction s using Finset.induction_on with
      | empty => dsimp [Part4.S, Part4.mul, Part4.sumA]; simp
      | @insert a s ha ih =>
        have hstep : Part4.sumA (insert a s) f = Part4.add (f a) (Part4.sumA s f) := by
          ext <;> simp [Part4.sumA, Part4.add, Finset.sum_insert ha]
        have haddM (x y : Part4) : Part4.S (Part4.mul M (Part4.add x y)) =
            Part4.S (Part4.mul M x) + Part4.S (Part4.mul M y) := by
          dsimp [Part4.S, Part4.mul, Part4.add]; ring
        rw [hstep, haddM, ih, Finset.sum_insert ha]
    unfold partVec
    rw [hlin]
    refine Finset.sum_congr rfl fun F _ => ?_
    split_ifs with hF
    · have hsm : Part4.S (Part4.mul M (Part4.smul (edgeWeight E F)
          (p4OfGraph (fromEdgeSet (edgeSub E F)) t).toPart4)) =
          edgeWeight E F * Part4.S (Part4.mul M (p4OfGraph (fromEdgeSet (edgeSub E F)) t).toPart4) := by
        dsimp [Part4.S, Part4.mul, Part4.smul]; ring
      rw [hsm, hpred]
    · dsimp [Part4.S, Part4.mul, Part4.zero]; ring
  have hS0 : Part4.S (partVec E t) = wQ ∅ := by
    have h := hS Part4.one (fun _ => 1) (fun p => by
      rw [Part4.one_mul]; cases p <;> dsimp [Part4.S, P4.toPart4] <;> norm_num)
    rw [Part4.one_mul] at h
    rw [h]; refine Finset.sum_congr rfl fun F _ => ?_
    rw [Set.empty_union]
    by_cases ha : (fromEdgeSet (edgeSub E F)).IsAcyclic
    · rw [if_pos ha, if_pos ha]; ring
    · rw [if_neg ha, if_neg ha]
  have hSE12 : Part4.S (Part4.mul Part4.E12 (partVec E t)) = wQ {s(t 0, t 1)} := by
    rw [hS Part4.E12 (fun p => if p.rel 0 1 then 0 else 1) (fun p => by
      cases p <;> dsimp [Part4.S, Part4.mul, Part4.E12, P4.toPart4, P4.rel] <;> norm_num)]
    refine Finset.sum_congr rfl fun F _ => ?_
    have hiff : (fromEdgeSet ({s(t 0, t 1)} ∪ edgeSub E F)).IsAcyclic ↔
        (fromEdgeSet (edgeSub E F)).IsAcyclic ∧ ¬ (fromEdgeSet (edgeSub E F)).Reachable (t 0) (t 1) := by
      have heq : fromEdgeSet ({s(t 0, t 1)} ∪ edgeSub E F) =
          fromEdgeSet (edgeSub E F) ⊔ SimpleGraph.edge (t 0) (t 1) := by
        rw [Set.union_comm, fromEdgeSet_union]; rfl
      rw [heq, isAcyclic_sup_fromEdgeSet_iff]
      constructor
      · rintro ⟨ha, hnr⟩
        refine ⟨ha, fun hr => ?_⟩
        rcases hnr hr with heq01 | hadj
        · exact (show (0 : Fin 4) ≠ 1 by decide) (ht heq01)
        · exact hne_e (by
            obtain ⟨i, hi, he⟩ := ((fromEdgeSet_adj _).mp hadj).1
            exact ⟨i, Finset.mem_univ _, he⟩)
      · rintro ⟨ha, hnr⟩; exact ⟨ha, fun hr => (hnr hr).elim⟩
    have hrel := p4OfGraph_rel (fromEdgeSet (edgeSub E F)) t 0 1
    by_cases ha : (fromEdgeSet (edgeSub E F)).IsAcyclic
    · by_cases hr : (fromEdgeSet (edgeSub E F)).Reachable (t 0) (t 1)
      · rw [if_pos ha, hrel.mpr hr, if_pos rfl, mul_zero, if_neg (fun h => (hiff.mp h).2 hr)]
      · have hrf : (p4OfGraph (fromEdgeSet (edgeSub E F)) t).rel 0 1 = false := by
          cases h' : (p4OfGraph (fromEdgeSet (edgeSub E F)) t).rel 0 1 with
          | false => rfl
          | true => exact (hr (hrel.mp h')).elim
        rw [if_pos ha, hrf, if_neg (by decide), mul_one, if_pos (hiff.mpr ⟨ha, hr⟩)]
    · rw [if_neg ha, if_neg (fun h => ha (hiff.mp h).1)]
  have hSE34 : Part4.S (Part4.mul Part4.E34 (partVec E t)) = wQ {s(t 2, t 3)} := by
    rw [hS Part4.E34 (fun p => if p.rel 2 3 then 0 else 1) (fun p => by
      cases p <;> dsimp [Part4.S, Part4.mul, Part4.E34, P4.toPart4, P4.rel] <;> norm_num)]
    refine Finset.sum_congr rfl fun F _ => ?_
    have hiff : (fromEdgeSet ({s(t 2, t 3)} ∪ edgeSub E F)).IsAcyclic ↔
        (fromEdgeSet (edgeSub E F)).IsAcyclic ∧ ¬ (fromEdgeSet (edgeSub E F)).Reachable (t 2) (t 3) := by
      have heq : fromEdgeSet ({s(t 2, t 3)} ∪ edgeSub E F) =
          fromEdgeSet (edgeSub E F) ⊔ SimpleGraph.edge (t 2) (t 3) := by
        rw [Set.union_comm, fromEdgeSet_union]; rfl
      rw [heq, isAcyclic_sup_fromEdgeSet_iff]
      constructor
      · rintro ⟨ha, hnr⟩
        refine ⟨ha, fun hr => ?_⟩
        rcases hnr hr with heq23 | hadj
        · exact (show (2 : Fin 4) ≠ 3 by decide) (ht heq23)
        · exact hne_f (by
            obtain ⟨i, hi, he⟩ := ((fromEdgeSet_adj _).mp hadj).1
            exact ⟨i, Finset.mem_univ _, he⟩)
      · rintro ⟨ha, hnr⟩; exact ⟨ha, fun hr => (hnr hr).elim⟩
    have hrel := p4OfGraph_rel (fromEdgeSet (edgeSub E F)) t 2 3
    by_cases ha : (fromEdgeSet (edgeSub E F)).IsAcyclic
    · by_cases hr : (fromEdgeSet (edgeSub E F)).Reachable (t 2) (t 3)
      · rw [if_pos ha, hrel.mpr hr, if_pos rfl, mul_zero, if_neg (fun h => (hiff.mp h).2 hr)]
      · have hrf : (p4OfGraph (fromEdgeSet (edgeSub E F)) t).rel 2 3 = false := by
          cases h' : (p4OfGraph (fromEdgeSet (edgeSub E F)) t).rel 2 3 with
          | false => rfl
          | true => exact (hr (hrel.mp h')).elim
        rw [if_pos ha, hrf, if_neg (by decide), mul_one, if_pos (hiff.mpr ⟨ha, hr⟩)]
    · rw [if_neg ha, if_neg (fun h => ha (hiff.mp h).1)]
  have hSR0 : Part4.S (Part4.mul Part4.R0 (partVec E t)) = wQ {s(t 0, t 1), s(t 2, t 3)} := by
    rw [hS Part4.R0 (fun p => match P4.mulOpt P4.r0 p with | some _ => 1 | none => 0) (fun p => by
      change Part4.S (Part4.mul P4.r0.toPart4 p.toPart4) = _
      rw [P4.mul_toPart4]
      cases P4.mulOpt P4.r0 p with
      | none => dsimp [Part4.S, Part4.zero]; norm_num
      | some r => cases r <;> dsimp [Part4.S, P4.toPart4] <;> norm_num)]
    refine Finset.sum_congr rfl fun F _ => ?_
    let G := fromEdgeSet (edgeSub E F)
    have hiff : (fromEdgeSet ({s(t 0, t 1), s(t 2, t 3)} ∪ edgeSub E F)).IsAcyclic ↔
        G.IsAcyclic ∧
        (match P4.mulOpt P4.r0 (p4OfGraph G t) with | some _ => True | none => False) := by
      have hG1 : fromEdgeSet ({s(t 0, t 1), s(t 2, t 3)} ∪ edgeSub E F) =
          (G ⊔ SimpleGraph.edge (t 0) (t 1)) ⊔ SimpleGraph.edge (t 2) (t 3) := by
        rw [show ({s(t 0, t 1), s(t 2, t 3)} : Set (Sym2 V)) ∪ edgeSub E F =
          (edgeSub E F ∪ {s(t 0, t 1)}) ∪ {s(t 2, t 3)} by ext x; simp; tauto,
          fromEdgeSet_union, fromEdgeSet_union]; rfl
      have hG1_ac : (G ⊔ SimpleGraph.edge (t 0) (t 1)).IsAcyclic ↔
          G.IsAcyclic ∧ ¬ G.Reachable (t 0) (t 1) := by
        rw [isAcyclic_sup_fromEdgeSet_iff]
        constructor
        · rintro ⟨ha, hnr⟩; refine ⟨ha, fun hr => ?_⟩
          rcases hnr hr with h | hadj
          · exact (show (0 : Fin 4) ≠ 1 by decide) (ht h)
          · exact hne_e (by obtain ⟨i, _, he⟩ := ((fromEdgeSet_adj _).mp hadj).1; exact ⟨i, Finset.mem_univ _, he⟩)
        · rintro ⟨ha, hnr⟩; exact ⟨ha, fun hr => (hnr hr).elim⟩
      have hne23_1 : ¬ (G ⊔ SimpleGraph.edge (t 0) (t 1)).Adj (t 2) (t 3) := by
        intro hadj; rcases hadj with hG | hE
        · exact hne_f (by obtain ⟨i, _, he⟩ := ((fromEdgeSet_adj _).mp hG).1; exact ⟨i, Finset.mem_univ _, he⟩)
        · have heq := ((fromEdgeSet_adj _).mp hE).1
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (show (2 : Fin 4) ≠ 0 by decide) (ht h1)
          · exact (show (2 : Fin 4) ≠ 1 by decide) (ht h1)
      have hmatch : ∀ p : P4,
          (match P4.mulOpt P4.r0 p with | some _ => True | none => False) ↔
          (p.rel 0 1 = false ∧ p.rel 2 3 = false ∧
            ¬ (p.rel 0 2 = true ∧ p.rel 1 3 = true) ∧
            ¬ (p.rel 0 3 = true ∧ p.rel 1 2 = true)) := by
        intro p; cases p <;> simp [P4.mulOpt, P4.join, P4.joinRel, P4.joinStep, P4.classify, P4.rel, P4.rank]
      rw [hG1, isAcyclic_sup_fromEdgeSet_iff, hG1_ac, hmatch]
      have hreach_sup : (G ⊔ SimpleGraph.edge (t 0) (t 1)).Reachable (t 2) (t 3) ↔
          G.Reachable (t 2) (t 3) ∨
          (G.Reachable (t 2) (t 0) ∧ G.Reachable (t 1) (t 3)) ∨
          (G.Reachable (t 2) (t 1) ∧ G.Reachable (t 0) (t 3)) := by
        constructor
        · intro ⟨w⟩
          have hwalk : ∀ {x y : V} (q : (G ⊔ SimpleGraph.edge (t 0) (t 1)).Walk x y),
              G.Reachable x y ∨
              (G.Reachable x (t 0) ∧ G.Reachable (t 1) y) ∨
              (G.Reachable x (t 1) ∧ G.Reachable (t 0) y) := by
            intro x y q; induction q with
            | nil => exact Or.inl .rfl
            | @cons x₁ x₂ _ hadj _ ih =>
              rcases hadj with hG | hE
              · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl (hG.reachable.trans h)
                · exact Or.inr (Or.inl ⟨hG.reachable.trans h1, h2⟩)
                · exact Or.inr (Or.inr ⟨hG.reachable.trans h1, h2⟩)
              · have heq := ((fromEdgeSet_adj _).mp hE).1
                rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
                rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rcases ih with h | ⟨_, h2⟩ | ⟨_, h2⟩
                  · exact Or.inr (Or.inl ⟨.rfl, h⟩)
                  · exact Or.inr (Or.inl ⟨.rfl, h2⟩)
                  · exact Or.inl h2
                · rcases ih with h | ⟨_, h2⟩ | ⟨_, h2⟩
                  · exact Or.inr (Or.inr ⟨.rfl, h⟩)
                  · exact Or.inl h2
                  · exact Or.inr (Or.inr ⟨.rfl, h2⟩)
          exact hwalk w
        · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact h.mono le_sup_left
          · have h01 : (G ⊔ SimpleGraph.edge (t 0) (t 1)).Adj (t 0) (t 1) :=
              Or.inr ((fromEdgeSet_adj _).mpr ⟨Set.mem_singleton _, fun h => (show (0 : Fin 4) ≠ 1 by decide) (ht h)⟩)
            exact (h1.mono le_sup_left).trans (h01.reachable.trans (h2.mono le_sup_left))
          · have h10 : (G ⊔ SimpleGraph.edge (t 0) (t 1)).Adj (t 1) (t 0) :=
              Or.inr ((fromEdgeSet_adj _).mpr ⟨by simp [Sym2.eq_swap], fun h => (show (1 : Fin 4) ≠ 0 by decide) (ht h)⟩)
            exact (h1.mono le_sup_left).trans (h10.reachable.trans (h2.mono le_sup_left))
      have hr01 := p4OfGraph_rel G t 0 1
      have hr23 := p4OfGraph_rel G t 2 3
      have hr02 := p4OfGraph_rel G t 0 2
      have hr13 := p4OfGraph_rel G t 1 3
      have hr03 := p4OfGraph_rel G t 0 3
      have hr12 := p4OfGraph_rel G t 1 2
      constructor
      · rintro ⟨⟨ha, hn01⟩, hnr⟩
        have hnot23 : ¬ (G ⊔ SimpleGraph.edge (t 0) (t 1)).Reachable (t 2) (t 3) := fun hr => by
          rcases hnr hr with heq | hadj
          · exact (show (2 : Fin 4) ≠ 3 by decide) (ht heq)
          · exact hne23_1 hadj
        rw [hreach_sup] at hnot23
        push Not at hnot23
        refine ⟨ha, by cases h : (p4OfGraph G t).rel 0 1 <;> simp_all,
          by cases h : (p4OfGraph G t).rel 2 3 <;> simp_all,
          fun ⟨h02, h13⟩ => hnot23.2.1 (hr02.mp h02).symm (hr13.mp h13),
          fun ⟨h03, h12⟩ => hnot23.2.2 (hr12.mp h12).symm (hr03.mp h03)⟩
      · rintro ⟨ha, h01, h23, hn1, hn2⟩
        refine ⟨⟨ha, fun hr => by rw [hr01.mpr hr] at h01; cases h01⟩, fun hr => ?_⟩
        rw [hreach_sup] at hr
        rcases hr with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hr23.mpr h] at h23; cases h23
        · exact (hn1 ⟨hr02.mpr h1.symm, hr13.mpr h2⟩).elim
        · exact (hn2 ⟨hr03.mpr h2, hr12.mpr h1.symm⟩).elim
    by_cases ha : G.IsAcyclic
    · cases hm : P4.mulOpt P4.r0 (p4OfGraph G t) with
      | none =>
        have hna : ¬ (fromEdgeSet ({s(t 0, t 1), s(t 2, t 3)} ∪ edgeSub E F)).IsAcyclic := by
          rw [hiff, hm]; simp
        rw [if_pos ha, mul_zero, if_neg hna]
      | some r =>
        have ha' : (fromEdgeSet ({s(t 0, t 1), s(t 2, t 3)} ∪ edgeSub E F)).IsAcyclic := by
          rw [hiff, hm]; exact ⟨ha, trivial⟩
        rw [if_pos ha, mul_one, if_pos ha']
    · have hna : ¬ (fromEdgeSet ({s(t 0, t 1), s(t 2, t 3)} ∪ edgeSub E F)).IsAcyclic := by
        rw [hiff]; exact fun h => ha h.1
      rw [if_neg ha, if_neg hna]
  dsimp only [Part4.Delta]
  rw [hSE12, hSE34, hS0, hSR0]

end PartVec

end ForestStability
