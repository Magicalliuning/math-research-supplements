import CartesianProductBound
import ReliabilityMonotonicity

/-! Universal edge-connectivity, unbalancedness, and bipartiteness obstructions for
graph joins `G ∨ H`, universal-set / dominating-clique graphs, lexicographic products
(graph blow-ups) `G[H]`, strong products `G ⊠ H`, and tensor (direct) products `G × H`
in Philip Weiss's half-connected spanning subgraph problem (MathOverflow 516850).

Main results:
* `universal_set_edge_conn_ge` and `half_universal_set_bound`: whenever every vertex in
  `S : Finset (Fin n)` is adjacent to every vertex outside `S`, `G` is
  `min S.card (n - S.card)`-edge-connected; hence every half-connected `G` satisfies
  `2 ^ (min S.card (n - S.card) + 1) ≤ (min S.card (n - S.card) + 2) * n ^ 2`.
* `graphJoin_edge_conn_ge` and `half_graphJoin_min_order_bound`: EVERY graph join
  `graphJoin G H` (`G : SimpleGraph (Fin m)`, `H : SimpleGraph (Fin n)`) is
  `min m n`-edge-connected, so half-connectedness forces the exponential unbalancedness
  bound `2 ^ (min m n + 1) ≤ (min m n + 2) * (m + n) ^ 2`.
* `half_equal_graphJoin_order_le_11` and `half_two_balanced_graphJoin_le_13`:
  every half-connected equal-order join `G ∨ H` (`m = n`) has `n ≤ 11` (`|V| ≤ 22`),
  and every 2-balanced join (`m ≤ n ≤ 2 * m`) has `m ≤ 13` (`|V| ≤ 39`).
* `lexProd_edge_conn_ge` and `half_lexProd_bound`: for any `lamG`-edge-connected `G`
  of minimum degree `≥ dG` and ANY `H : SimpleGraph (Fin n)` (even `H = ⊥`), the
  lexicographic product (blow-up) `G[H]` is `min (lamG * n^2) (dG * n)`-edge-connected.
* `connected_lexProd_edge_conn_ge`, `half_connected_lexProd_bound`, and
  `half_balanced_lexProd_lt_22`: for EVERY connected `G` (`m ≥ 2`) and EVERY `H`
  (`n ≥ 1`), `G[H]` is `n`-edge-connected, forcing `2 ^ (n + 1) ≤ (n + 2) * (m * n) ^ 2`;
  in particular, whenever `2 ≤ m ≤ n` and `22 ≤ n`, `¬ IsHalfConnected (lexProd G H)`.
* `cartesianProd_le_strongProd`, `strongProd_le_lexProd`, `strongProd_edge_conn_ge`,
  and `half_strongProd_bound`: Xu–Yang edge-connectivity and half-connected bounds
  propagate to all strong products `G ⊠ H`.
* `tensorProd_bipartite_left`, `tensorProd_bipartite_right`, and
  `bipartite_tensorProd_not_half`: any tensor (direct) product `G × H` with `3 ≤ m * n`
  where either factor is bipartite is bipartite and never half-connected. -/
namespace OMA.S_half_connected_spanning_subgraphs.JoinAndBlowup
open SimpleGraph Finset Degenerate Structure EdgeConnectivity BipartiteApex
open ChromaticJoin CartesianProduct Monotonicity
open scoped Classical

/-! ### Part 1: Universal complete-bipartite-span & graph-join bounds -/

/-- Elementary cut inequality for complete bipartite links between two sets of sizes `m` and `n`:
if `a ≤ m`, `b ≤ n`, and `1 ≤ a + b ≤ m + n - 1`, then
`min m n ≤ a * (n - b) + (m - a) * b`. -/
private lemma complete_bipartite_cut_ge {m n a b : ℕ}
    (ha : a ≤ m) (hb : b ≤ n) (hpos : 1 ≤ a + b) (hlt : a + b < m + n) :
    min m n ≤ a * (n - b) + (m - a) * b := by
  by_cases ha0 : a = 0
  · subst ha0
    have hb1 : 1 ≤ b := by omega
    have : m ≤ m * b := by nlinarith
    simp only [zero_mul, zero_add, Nat.sub_zero]
    exact le_trans (min_le_left m n) this
  · by_cases ham : a = m
    · rw [ham]
      have hnb1 : 1 ≤ n - b := by omega
      have : m ≤ m * (n - b) := by nlinarith
      simp only [Nat.sub_self, zero_mul, add_zero]
      exact le_trans (min_le_left m n) this
    · by_cases hhalf : a ≤ m - a
      · have h1 : a * b ≤ (m - a) * b := Nat.mul_le_mul_right b hhalf
        have h2 : a * (n - b) + a * b = a * n := by
          rw [← mul_add, Nat.sub_add_cancel hb]
        have ha1 : 1 ≤ a := by omega
        have h3 : n ≤ a * n := by nlinarith
        exact le_trans (min_le_right m n) (by omega)
      · have hge : m - a ≤ a := by omega
        have h1 : (m - a) * (n - b) ≤ a * (n - b) := Nat.mul_le_mul_right (n - b) hge
        have h2 : (m - a) * (n - b) + (m - a) * b = (m - a) * n := by
          rw [← mul_add, Nat.sub_add_cancel hb]
        have hma : 1 ≤ m - a := by omega
        have h3 : n ≤ (m - a) * n := by nlinarith
        exact le_trans (min_le_right m n) (by omega)

/-- Counting pairs across a complete bipartite span between disjoint `S` and `Sᶜ`. -/
private lemma cutEdges_ge_of_complete_between {n : ℕ} {G : SimpleGraph (Fin n)}
    {S : Finset (Fin n)} (hS : ∀ u ∈ S, ∀ v ∈ Sᶜ, G.Adj u v)
    (A : Finset (Fin n)) :
    (A ∩ S).card * (Aᶜ ∩ Sᶜ).card + (Aᶜ ∩ S).card * (A ∩ Sᶜ).card ≤
      (cutEdges G A).ncard := by
  let P₁ : Finset (Fin n × Fin n) := (A ∩ S) ×ˢ (Aᶜ ∩ Sᶜ)
  let P₂ : Finset (Fin n × Fin n) := (Aᶜ ∩ S) ×ˢ (A ∩ Sᶜ)
  have hdisj : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]
    rintro ⟨u, v⟩ h1 h2
    have huA : u ∈ A := (mem_inter.mp (mem_product.mp h1).1).1
    have huAc : u ∈ Aᶜ := (mem_inter.mp (mem_product.mp h2).1).1
    exact mem_compl.mp huAc huA
  let P : Finset (Fin n × Fin n) := P₁ ∪ P₂
  have hPcard : P.card = (A ∩ S).card * (Aᶜ ∩ Sᶜ).card + (Aᶜ ∩ S).card * (A ∩ Sᶜ).card := by
    rw [card_union_of_disjoint hdisj, card_product, card_product]
  rw [← hPcard, ← Set.ncard_coe_finset P]
  let f : Fin n × Fin n → Sym2 (Fin n) := fun p => s(p.1, p.2)
  have hinj : Set.InjOn f ↑P := by
    rintro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
    have h1S : u₁ ∈ S ∧ v₁ ∈ Sᶜ := by
      rcases mem_union.mp (Finset.mem_coe.mp h1) with h | h
      · exact ⟨(mem_inter.mp (mem_product.mp h).1).2, (mem_inter.mp (mem_product.mp h).2).2⟩
      · exact ⟨(mem_inter.mp (mem_product.mp h).1).2, (mem_inter.mp (mem_product.mp h).2).2⟩
    have h2S : u₂ ∈ S ∧ v₂ ∈ Sᶜ := by
      rcases mem_union.mp (Finset.mem_coe.mp h2) with h | h
      · exact ⟨(mem_inter.mp (mem_product.mp h).1).2, (mem_inter.mp (mem_product.mp h).2).2⟩
      · exact ⟨(mem_inter.mp (mem_product.mp h).1).2, (mem_inter.mp (mem_product.mp h).2).2⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact False.elim (mem_compl.mp h2S.2 h1S.1)
  have hsub : f '' (↑P : Set (Fin n × Fin n)) ⊆ cutEdges G A := by
    rintro _ ⟨⟨u, v⟩, hp, rfl⟩
    rcases mem_union.mp (Finset.mem_coe.mp hp) with h | h
    · obtain ⟨huA, huS⟩ := mem_inter.mp (mem_product.mp h).1
      obtain ⟨hvAc, hvSc⟩ := mem_inter.mp (mem_product.mp h).2
      exact ⟨(mem_edgeSet G).mpr (hS u huS v hvSc),
        ⟨u, huA, Sym2.mem_mk_left u v⟩, ⟨v, hvAc, Sym2.mem_mk_right u v⟩⟩
    · obtain ⟨huAc, huS⟩ := mem_inter.mp (mem_product.mp h).1
      obtain ⟨hvA, hvSc⟩ := mem_inter.mp (mem_product.mp h).2
      exact ⟨(mem_edgeSet G).mpr (hS u huS v hvSc),
        ⟨v, hvA, Sym2.mem_mk_right u v⟩, ⟨u, huAc, Sym2.mem_mk_left u v⟩⟩
  rw [← hinj.ncard_image]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

/-- Any graph `G : SimpleGraph (Fin n)` with a complete bipartite span between `S` and `Sᶜ`
is `min S.card (n - S.card)`-edge-connected. -/
theorem universal_set_edge_conn_ge {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hS : ∀ u ∈ S, ∀ v ∈ Sᶜ, G.Adj u v) :
    IsEdgeConnected G (min S.card (n - S.card)) := by
  intro A hAne hAne_univ
  let a := (A ∩ S).card
  let b := (A ∩ Sᶜ).card
  have hAcard : A.card = a + b := by
    have hunion : (A ∩ S) ∪ (A ∩ Sᶜ) = A := by
      ext v; simp only [mem_union, mem_inter, mem_compl]; tauto
    have hdisj : Disjoint (A ∩ S) (A ∩ Sᶜ) :=
      Disjoint.mono inter_subset_right inter_subset_right disjoint_compl_right
    rw [← hunion, card_union_of_disjoint hdisj]
  have hScard : S.card = a + (Aᶜ ∩ S).card := by
    have hunion : (A ∩ S) ∪ (Aᶜ ∩ S) = S := by
      ext v; simp only [mem_union, mem_inter, mem_compl]; tauto
    have hdisj : Disjoint (A ∩ S) (Aᶜ ∩ S) :=
      Disjoint.mono inter_subset_left inter_subset_left disjoint_compl_right
    conv_lhs => rw [← hunion]
    rw [card_union_of_disjoint hdisj]
  have hSccard : Sᶜ.card = b + (Aᶜ ∩ Sᶜ).card := by
    have hunion : (A ∩ Sᶜ) ∪ (Aᶜ ∩ Sᶜ) = Sᶜ := by
      ext v; simp only [mem_union, mem_inter, mem_compl]; tauto
    have hdisj : Disjoint (A ∩ Sᶜ) (Aᶜ ∩ Sᶜ) :=
      Disjoint.mono inter_subset_left inter_subset_left disjoint_compl_right
    conv_lhs => rw [← hunion]
    rw [card_union_of_disjoint hdisj]
  have hSc_eq : Sᶜ.card = n - S.card := by
    rw [card_compl, Fintype.card_fin]
  have hApos : 1 ≤ A.card := card_pos.mpr hAne
  have hAlt : A.card < n := by
    have hlt := Finset.card_lt_card (ssubset_univ_iff.mpr hAne_univ)
    simpa [Fintype.card_fin] using hlt
  have hS_le : S.card ≤ n := by
    simpa [Fintype.card_fin] using card_le_univ S
  have hcb := complete_bipartite_cut_ge (m := S.card) (n := n - S.card) (a := a) (b := b)
    (by omega) (by omega) (by omega) (by omega)
  have hcut := cutEdges_ge_of_complete_between hS A
  have h1 : (Aᶜ ∩ Sᶜ).card = (n - S.card) - b := by omega
  have h2 : (Aᶜ ∩ S).card = S.card - a := by omega
  rw [h1, h2] at hcut
  exact le_trans hcb hcut

/-- Universal bound for any half-connected graph having a complete bipartite span `(S, Sᶜ)`:
`2 ^ (min |S| (n - |S|) + 1) ≤ (min |S| (n - |S|) + 2) * n ^ 2`. -/
theorem half_universal_set_bound {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    {S : Finset (Fin n)} (hS : ∀ u ∈ S, ∀ v ∈ Sᶜ, G.Adj u v)
    (hhalf : IsHalfConnected G) :
    2 ^ (min S.card (n - S.card) + 1) ≤ (min S.card (n - S.card) + 2) * n ^ 2 := by
  have hec := universal_set_edge_conn_ge hS
  by_contra hlt
  push Not at hlt
  exact (edge_conn_gt_half hn hec hlt).2 hhalf

/-- Every graph join `G ∨ H` (`m` and `n` vertices) is `min m n`-edge-connected,
with zero assumptions on `G` or `H`. -/
theorem graphJoin_edge_conn_ge {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) :
    IsEdgeConnected (graphJoin G H) (min m n) := by
  let S : Finset (Fin (m + n)) := Finset.univ.image (Fin.castAdd n)
  have hScard : S.card = m := by
    dsimp only [S]
    rw [card_image_of_injective _ (Fin.castAdd_injective m n), card_univ, Fintype.card_fin]
  have hS : ∀ u ∈ S, ∀ v ∈ Sᶜ, (graphJoin G H).Adj u v := by
    intro u hu v hv
    obtain ⟨x, _, rfl⟩ := mem_image.mp hu
    have hv_ge : m ≤ v.val := by
      by_contra hlt
      have hvS : v ∈ S := mem_image.mpr ⟨⟨v.val, by omega⟩, mem_univ _, Fin.ext rfl⟩
      exact mem_compl.mp hv hvS
    let y : Fin n := ⟨v.val - m, by have := v.isLt; omega⟩
    have hvy : Fin.natAdd m y = v := Fin.ext (by dsimp only [Fin.natAdd, y]; omega)
    rw [← hvy]
    exact graphJoin_adj_left_right G H x y
  have hec := universal_set_edge_conn_ge hS
  rwa [hScard, Nat.add_sub_cancel_left] at hec

/-- Universal unbalancedness theorem for arbitrary graph joins `G ∨ H`:
if `G ∨ H` is half-connected (`2 ≤ m + n`), then `min m n = O(log (m + n))` via
`2 ^ (min m n + 1) ≤ (min m n + 2) * (m + n) ^ 2`. -/
theorem half_graphJoin_min_order_bound {m n : ℕ} (hmn : 2 ≤ m + n)
    {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
    (hhalf : IsHalfConnected (graphJoin G H)) :
    2 ^ (min m n + 1) ≤ (min m n + 2) * (m + n) ^ 2 := by
  have hec := graphJoin_edge_conn_ge G H
  by_contra hlt
  push Not at hlt
  exact (edge_conn_gt_half hmn hec hlt).2 hhalf

private lemma equal_join_ineq {n : ℕ} (hn : 12 ≤ n) :
    (n + 2) * (2 * n) ^ 2 < 2 ^ (n + 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h12 : n < 12
    · have : n + 1 = 12 := by omega
      rw [this]; norm_num
    · have ih' := ih (by omega)
      have hpow : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by rw [pow_succ']
      rw [hpow]
      have hgrow : (n + 1 + 2) * (2 * (n + 1)) ^ 2 ≤ 2 * ((n + 2) * (2 * n) ^ 2) := by
        have h1 : (n + 1 + 2) * (2 * (n + 1)) ^ 2 = 4 * n ^ 3 + 20 * n ^ 2 + 28 * n + 12 := by ring
        have h2 : 2 * ((n + 2) * (2 * n) ^ 2) = 8 * n ^ 3 + 16 * n ^ 2 := by ring
        rw [h1, h2]
        have hn12 : 12 ≤ n := by omega
        nlinarith [sq_nonneg n]
      omega

/-- Every half-connected equal-order graph join `G ∨ H` (`|V(G)| = |V(H)| = n`)
satisfies `n ≤ 11` (order `2 * n ≤ 22`), for arbitrary `G` and `H`. -/
theorem half_equal_graphJoin_order_le_11 {n : ℕ} (hn : 1 ≤ n)
    {G H : SimpleGraph (Fin n)} (hhalf : IsHalfConnected (graphJoin G H)) :
    n ≤ 11 := by
  have hb := half_graphJoin_min_order_bound (by omega) hhalf
  rw [min_self, show n + n = 2 * n by ring] at hb
  by_contra hgt
  have := equal_join_ineq (show 12 ≤ n by omega)
  omega

private lemma two_balanced_join_ineq {m : ℕ} (hm : 14 ≤ m) :
    (m + 2) * (3 * m) ^ 2 < 2 ^ (m + 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h14 : m < 14
    · have : m + 1 = 14 := by omega
      rw [this]; norm_num
    · have ih' := ih (by omega)
      have hpow : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by rw [pow_succ']
      rw [hpow]
      have hgrow : (m + 1 + 2) * (3 * (m + 1)) ^ 2 ≤ 2 * ((m + 2) * (3 * m) ^ 2) := by
        have h1 : (m + 1 + 2) * (3 * (m + 1)) ^ 2 = 9 * m ^ 3 + 45 * m ^ 2 + 63 * m + 27 := by ring
        have h2 : 2 * ((m + 2) * (3 * m) ^ 2) = 18 * m ^ 3 + 36 * m ^ 2 := by ring
        rw [h1, h2]
        have hm14 : 14 ≤ m := by omega
        nlinarith [sq_nonneg m]
      omega

/-- Every half-connected 2-balanced graph join `G ∨ H` (`m ≤ n ≤ 2 * m`)
satisfies `m ≤ 13` (hence `m + n ≤ 39`), for arbitrary `G` and `H`. -/
theorem half_two_balanced_graphJoin_le_13 {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (h2m : n ≤ 2 * m)
    {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
    (hhalf : IsHalfConnected (graphJoin G H)) :
    m ≤ 13 := by
  have hb := half_graphJoin_min_order_bound (by omega) hhalf
  rw [min_eq_left hmn] at hb
  have hsq : (m + n) ^ 2 ≤ (3 * m) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hb2 : 2 ^ (m + 1) ≤ (m + 2) * (3 * m) ^ 2 :=
    le_trans hb (Nat.mul_le_mul_left _ hsq)
  by_contra hgt
  have := two_balanced_join_ineq (show 14 ≤ m by omega)
  omega

/-! ### Part 2: Lexicographic products (graph blow-ups) `G[H]` -/

/-- Lexicographic product (graph blow-up) `G[H]` on `Fin (m * n)` indexed via `finProdFinEquiv`:
`(u₁, v₁) ~ (u₂, v₂)` iff `G.Adj u₁ u₂`, or `u₁ = u₂ ∧ H.Adj v₁ v₂`. -/
def lexProd {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) :
    SimpleGraph (Fin (m * n)) where
  Adj x y :=
    let p := finProdFinEquiv.symm x
    let q := finProdFinEquiv.symm y
    G.Adj p.1 q.1 ∨ (p.1 = q.1 ∧ H.Adj p.2 q.2)
  symm := ⟨by
    intro x y h
    rcases h with h1 | ⟨h1, h2⟩
    · exact Or.inl h1.symm
    · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨by
    intro x h
    rcases h with h1 | ⟨_, h2⟩
    · exact h1.ne rfl
    · exact h2.ne rfl⟩

lemma lexProd_adj_iff {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n))
    (u₁ u₂ : Fin m) (v₁ v₂ : Fin n) :
    (lexProd G H).Adj (finProdFinEquiv (u₁, v₁)) (finProdFinEquiv (u₂, v₂)) ↔
      G.Adj u₁ u₂ ∨ (u₁ = u₂ ∧ H.Adj v₁ v₂) := by
  simp only [lexProd, Equiv.symm_apply_apply]

/-- Elementary fiber-pair inequality: for `1 ≤ a < n` and `0 ≤ b ≤ n`,
`n ≤ a * (n - b) + (n - a) * b`. -/
private lemma fiber_cross_ge {n a b : ℕ} (ha1 : 1 ≤ a) (han : a < n) (hb : b ≤ n) :
    n ≤ a * (n - b) + (n - a) * b := by
  by_cases hhalf : a ≤ n - a
  · have h1 : a * b ≤ (n - a) * b := Nat.mul_le_mul_right b hhalf
    have h2 : a * (n - b) + a * b = a * n := by rw [← mul_add, Nat.sub_add_cancel hb]
    have h3 : n ≤ a * n := by nlinarith
    omega
  · have hge : n - a ≤ a := by omega
    have h1 : (n - a) * (n - b) ≤ a * (n - b) := Nat.mul_le_mul_right (n - b) hge
    have h2 : (n - a) * (n - b) + (n - a) * b = (n - a) * n := by rw [← mul_add, Nat.sub_add_cancel hb]
    have hna : 1 ≤ n - a := by omega
    have h3 : n ≤ (n - a) * n := by nlinarith
    omega

/-- Universal edge-connectivity lower bound for lexicographic products (blow-ups) `G[H]`:
if `G : SimpleGraph (Fin m)` (`m ≥ 2`) is `lamG`-edge-connected with minimum degree `≥ dG`,
then for EVERY graph `H : SimpleGraph (Fin n)` (`n ≥ 1`, even `H = ⊥`),
`G[H]` is `min (lamG * n ^ 2) (dG * n)`-edge-connected. -/
theorem lexProd_edge_conn_ge {m n lamG dG : ℕ} (_hm : 2 ≤ m) (hn : 1 ≤ n)
    {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
    (hlamG : IsEdgeConnected G lamG)
    (hdG : ∀ u : Fin m, dG ≤ G.degree u) :
    IsEdgeConnected (lexProd G H) (min (lamG * n ^ 2) (dG * n)) := by
  intro A hAne hAne_univ
  let fib (u : Fin m) : Finset (Fin n) :=
    Finset.univ.filter fun v => finProdFinEquiv (u, v) ∈ A
  by_cases hsplit : ∃ u : Fin m, 1 ≤ (fib u).card ∧ (fib u).card < n
  · -- Case 1: some fiber u is strictly split (1 ≤ a_u < n).
    -- Every neighbor w ∈ G.neighborFinset u contributes ≥ n distinct cut edges!
    obtain ⟨u, ha1, han⟩ := hsplit
    let nb := G.neighborFinset u
    let P (w : Fin m) : Finset (Fin n × Fin n) :=
      (fib u ×ˢ (fib w)ᶜ) ∪ ((fib u)ᶜ ×ˢ fib w)
    have hPcard : ∀ w : Fin m, n ≤ (P w).card := by
      intro w
      have hdisj : Disjoint (fib u ×ˢ (fib w)ᶜ) ((fib u)ᶜ ×ˢ fib w) := by
        rw [Finset.disjoint_left]
        rintro ⟨v₁, v₂⟩ h1 h2
        exact mem_compl.mp (mem_product.mp h2).1 (mem_product.mp h1).1
      rw [card_union_of_disjoint hdisj, card_product, card_product, card_compl, card_compl,
        Fintype.card_fin]
      have hbw : (fib w).card ≤ n := by simpa [Fintype.card_fin] using card_le_univ (fib w)
      exact fiber_cross_ge ha1 han hbw
    let Tot : Finset (Σ _w : Fin m, Fin n × Fin n) := nb.sigma P
    have hTot_card : nb.card * n ≤ Tot.card := by
      rw [card_sigma]
      calc nb.card * n = ∑ _w ∈ nb, n := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ w ∈ nb, (P w).card := sum_le_sum fun w _ => hPcard w
    let f : (Σ _w : Fin m, Fin n × Fin n) → Sym2 (Fin (m * n)) :=
      fun ⟨w, v₁, v₂⟩ => s(finProdFinEquiv (u, v₁), finProdFinEquiv (w, v₂))
    have hinj : Set.InjOn f ↑Tot := by
      rintro ⟨w₁, a₁, b₁⟩ h1 ⟨w₂, a₂, b₂⟩ h2 heq
      have hw₁ : G.Adj u w₁ := (mem_neighborFinset G u w₁).mp (mem_sigma.mp (Finset.mem_coe.mp h1)).1
      have hw₂ : G.Adj u w₂ := (mem_neighborFinset G u w₂).mp (mem_sigma.mp (Finset.mem_coe.mp h2)).1
      rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · obtain ⟨_, h1b⟩ := Prod.mk.inj (finProdFinEquiv.injective hx)
        obtain ⟨h2a, h2b⟩ := Prod.mk.inj (finProdFinEquiv.injective hy)
        subst h1b; subst h2a; subst h2b; rfl
      · have hp1 := Prod.mk.inj (finProdFinEquiv.injective hx)
        exact False.elim (G.ne_of_adj hw₂ hp1.1)
    have hsub : f '' (↑Tot : Set _) ⊆ cutEdges (lexProd G H) A := by
      rintro _ ⟨⟨w, v₁, v₂⟩, hm, rfl⟩
      obtain ⟨hw, hp⟩ := mem_sigma.mp (Finset.mem_coe.mp hm)
      have hadjG : G.Adj u w := (mem_neighborFinset G u w).mp hw
      have hadjL : (lexProd G H).Adj (finProdFinEquiv (u, v₁)) (finProdFinEquiv (w, v₂)) :=
        (lexProd_adj_iff G H u w v₁ v₂).mpr (Or.inl hadjG)
      rcases mem_union.mp hp with h | h
      · have hv₁A : finProdFinEquiv (u, v₁) ∈ A := (mem_filter.mp (mem_product.mp h).1).2
        have hv₂Ac : finProdFinEquiv (w, v₂) ∈ Aᶜ := by
          rw [mem_compl]; intro hmA
          exact mem_compl.mp (mem_product.mp h).2 (mem_filter.mpr ⟨mem_univ _, hmA⟩)
        exact ⟨(mem_edgeSet _).mpr hadjL,
          ⟨_, hv₁A, Sym2.mem_mk_left _ _⟩, ⟨_, hv₂Ac, Sym2.mem_mk_right _ _⟩⟩
      · have hv₁Ac : finProdFinEquiv (u, v₁) ∈ Aᶜ := by
          rw [mem_compl]; intro hmA
          exact mem_compl.mp (mem_product.mp h).1 (mem_filter.mpr ⟨mem_univ _, hmA⟩)
        have hv₂A : finProdFinEquiv (w, v₂) ∈ A := (mem_filter.mp (mem_product.mp h).2).2
        exact ⟨(mem_edgeSet _).mpr hadjL,
          ⟨_, hv₂A, Sym2.mem_mk_right _ _⟩, ⟨_, hv₁Ac, Sym2.mem_mk_left _ _⟩⟩
    have hcut_ge : Tot.card ≤ (cutEdges (lexProd G H) A).ncard := by
      rw [← Set.ncard_coe_finset Tot, ← hinj.ncard_image]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    have hdeg_eq : nb.card = G.degree u := card_neighborFinset_eq_degree G u
    have hdG_le : dG * n ≤ nb.card * n := Nat.mul_le_mul_right n (hdeg_eq ▸ hdG u)
    exact le_trans (min_le_right _ _) (le_trans hdG_le (le_trans hTot_card hcut_ge))
  · -- Case 2: every fiber is either empty or full!
    -- Project A to S ⊆ Fin m; S is a nontrivial cut of G, and each cut edge of G lifts to n^2 edges.
    push Not at hsplit
    have hfib_0n : ∀ u : Fin m, fib u = ∅ ∨ fib u = Finset.univ := by
      intro u
      by_cases h0 : (fib u).card = 0
      · exact Or.inl (card_eq_zero.mp h0)
      · have hge : n ≤ (fib u).card := hsplit u (by omega)
        exact Or.inr (eq_univ_of_card (fib u) (by have := card_le_univ (fib u); simp [Fintype.card_fin] at this ⊢; omega))
    let S : Finset (Fin m) := Finset.univ.filter fun u => fib u = Finset.univ
    have hmemA_iff : ∀ (u : Fin m) (v : Fin n), finProdFinEquiv (u, v) ∈ A ↔ u ∈ S := by
      intro u v
      simp only [S, mem_filter, mem_univ, true_and]
      rcases hfib_0n u with hem | hfull
      · constructor
        · intro hmA
          have : v ∈ fib u := mem_filter.mpr ⟨mem_univ _, hmA⟩
          rw [hem] at this; exact False.elim (notMem_empty v this)
        · intro hfull
          rw [hem] at hfull
          have h0 : (Finset.univ : Finset (Fin n)).card = 0 := by rw [← hfull, card_empty]
          rw [card_univ, Fintype.card_fin] at h0; omega
      · constructor
        · intro _; exact hfull
        · intro _
          have : v ∈ fib u := by rw [hfull]; exact mem_univ v
          exact (mem_filter.mp this).2
    have hSne : S.Nonempty := by
      obtain ⟨x, hxA⟩ := hAne
      obtain ⟨⟨u, v⟩, rfl⟩ := finProdFinEquiv.surjective x
      exact ⟨u, (hmemA_iff u v).mp hxA⟩
    have hSne_univ : S ≠ Finset.univ := by
      intro hall
      apply hAne_univ
      ext x
      obtain ⟨⟨u, v⟩, rfl⟩ := finProdFinEquiv.surjective x
      simp only [mem_univ, iff_true]
      exact (hmemA_iff u v).mpr (hall ▸ mem_univ u)
    have hcutG : lamG ≤ (cutEdges G S).ncard := hlamG S hSne hSne_univ
    -- Map each (e ∈ cutEdges G S, v₁ : Fin n, v₂ : Fin n) injectively into cutEdges (lexProd G H) A
    -- Order endpoints of e by u ∈ S, w ∈ Sᶜ!
    let CrossG : Finset (Fin m × Fin m) := (S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2
    have hCrossG_card : (cutEdges G S).ncard = CrossG.card := by
      rw [← Set.ncard_coe_finset CrossG]
      symm
      refine Set.ncard_congr (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
      · rintro ⟨u, w⟩ hp
        obtain ⟨hprod, hadj⟩ := mem_filter.mp (Finset.mem_coe.mp hp)
        obtain ⟨huS, hwSc⟩ := mem_product.mp hprod
        exact ⟨(mem_edgeSet G).mpr hadj, ⟨u, huS, Sym2.mem_mk_left u w⟩, ⟨w, hwSc, Sym2.mem_mk_right u w⟩⟩
      · rintro ⟨u₁, w₁⟩ ⟨u₂, w₂⟩ h1 h2 heq
        have hu1 := (mem_product.mp (mem_filter.mp (Finset.mem_coe.mp h1)).1).1
        have hw2 := (mem_product.mp (mem_filter.mp (Finset.mem_coe.mp h2)).1).2
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact False.elim (mem_compl.mp hw2 hu1)
      · intro e he
        induction e using Sym2.ind with
        | _ x y =>
          obtain ⟨hadj, ⟨a, haS, hamem⟩, ⟨b, hbSc, hbmem⟩⟩ := he
          have hadjG : G.Adj x y := (mem_edgeSet G).mp hadj
          rcases Sym2.mem_iff.mp hamem with rfl | rfl <;> rcases Sym2.mem_iff.mp hbmem with rfl | rfl
          · exact False.elim (mem_compl.mp hbSc haS)
          · exact ⟨(a, b), Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨haS, hbSc⟩, hadjG⟩), rfl⟩
          · exact ⟨(a, b), Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨haS, hbSc⟩, hadjG.symm⟩), Sym2.eq_swap⟩
          · exact False.elim (mem_compl.mp hbSc haS)
    let LiftSet : Finset ((Fin m × Fin m) × (Fin n × Fin n)) :=
      CrossG ×ˢ (Finset.univ ×ˢ Finset.univ)
    have hLift_card : LiftSet.card = CrossG.card * n ^ 2 := by
      dsimp only [LiftSet]
      rw [card_product, card_product, card_univ, Fintype.card_fin]
      ring
    let g : (Fin m × Fin m) × (Fin n × Fin n) → Sym2 (Fin (m * n)) :=
      fun ⟨⟨u, w⟩, ⟨v₁, v₂⟩⟩ => s(finProdFinEquiv (u, v₁), finProdFinEquiv (w, v₂))
    have hginj : Set.InjOn g ↑LiftSet := by
      rintro ⟨⟨u₁, w₁⟩, ⟨a₁, b₁⟩⟩ h1 ⟨⟨u₂, w₂⟩, ⟨a₂, b₂⟩⟩ h2 heq
      have hu1S : u₁ ∈ S := (mem_product.mp (mem_filter.mp (mem_product.mp (Finset.mem_coe.mp h1)).1).1).1
      have hw2Sc : w₂ ∈ Sᶜ := (mem_product.mp (mem_filter.mp (mem_product.mp (Finset.mem_coe.mp h2)).1).1).2
      rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · obtain ⟨h1a, h1b⟩ := Prod.mk.inj (finProdFinEquiv.injective hx)
        obtain ⟨h2a, h2b⟩ := Prod.mk.inj (finProdFinEquiv.injective hy)
        subst h1a; subst h1b; subst h2a; subst h2b; rfl
      · have hp1 := Prod.mk.inj (finProdFinEquiv.injective hx)
        exact False.elim (mem_compl.mp hw2Sc (hp1.1 ▸ hu1S))
    have hgsub : g '' (↑LiftSet : Set _) ⊆ cutEdges (lexProd G H) A := by
      rintro _ ⟨⟨⟨u, w⟩, ⟨v₁, v₂⟩⟩, hm, rfl⟩
      have hcr := (mem_product.mp (Finset.mem_coe.mp hm)).1
      obtain ⟨hprod, hadjG⟩ := mem_filter.mp hcr
      obtain ⟨huS, hwSc⟩ := mem_product.mp hprod
      have hv₁A : finProdFinEquiv (u, v₁) ∈ A := (hmemA_iff u v₁).mpr huS
      have hv₂Ac : finProdFinEquiv (w, v₂) ∈ Aᶜ := by
        rw [mem_compl]; intro hmA; exact mem_compl.mp hwSc ((hmemA_iff w v₂).mp hmA)
      exact ⟨(mem_edgeSet _).mpr ((lexProd_adj_iff G H u w v₁ v₂).mpr (Or.inl hadjG)),
        ⟨_, hv₁A, Sym2.mem_mk_left _ _⟩, ⟨_, hv₂Ac, Sym2.mem_mk_right _ _⟩⟩
    have hcut_ge : LiftSet.card ≤ (cutEdges (lexProd G H) A).ncard := by
      rw [← Set.ncard_coe_finset LiftSet, ← hginj.ncard_image]
      exact Set.ncard_le_ncard hgsub (Set.toFinite _)
    have hlam_mul : lamG * n ^ 2 ≤ CrossG.card * n ^ 2 :=
      Nat.mul_le_mul_right (n ^ 2) (hCrossG_card ▸ hcutG)
    exact le_trans (min_le_left _ _) (le_trans hlam_mul (hLift_card ▸ hcut_ge))

/-- Half-connected lexicographic product bound:
`2 ^ (L + 1) ≤ (L + 2) * (m * n) ^ 2` where `L = min (lamG * n ^ 2) (dG * n)`. -/
theorem half_lexProd_bound {m n lamG dG : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
    (hlamG : IsEdgeConnected G lamG)
    (hdG : ∀ u : Fin m, dG ≤ G.degree u)
    (hhalf : IsHalfConnected (lexProd G H)) :
    2 ^ (min (lamG * n ^ 2) (dG * n) + 1) ≤ (min (lamG * n ^ 2) (dG * n) + 2) * (m * n) ^ 2 := by
  have hec := lexProd_edge_conn_ge (H := H) hm hn hlamG hdG
  have hmn : 2 ≤ m * n := by nlinarith
  by_contra hlt
  push Not at hlt
  exact (edge_conn_gt_half hmn hec hlt).2 hhalf

/-- Every blow-up `G[H]` of ANY connected graph `G` (`m ≥ 2`) by ANY graph `H` (`n ≥ 1`)
is `n`-edge-connected. -/
theorem connected_lexProd_edge_conn_ge {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    {G : SimpleGraph (Fin m)} (hGc : G.Connected) (H : SimpleGraph (Fin n)) :
    IsEdgeConnected (lexProd G H) n := by
  have hlam1 : IsEdgeConnected G 1 := by
    intro A hAne hAne_univ
    obtain ⟨u, huA⟩ := hAne
    have hAc_ne : Aᶜ.Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty, compl_eq_empty_iff] at hem
      exact hAne_univ hem
    obtain ⟨v, hvAc⟩ := hAc_ne
    obtain ⟨w⟩ := hGc u v
    have hex : ∃ x y : Fin m, G.Adj x y ∧ x ∈ A ∧ y ∈ Aᶜ := by
      clear hAne_univ
      induction w with
      | nil => exact False.elim (mem_compl.mp hvAc huA)
      | @cons a b c hadj _ ih =>
        by_cases hb : b ∈ A
        · exact ih hb hvAc
        · exact ⟨a, b, hadj, huA, mem_compl.mpr hb⟩
    obtain ⟨x, y, hadj, hxA, hyAc⟩ := hex
    exact (Set.ncard_pos (Set.toFinite _)).mpr
      ⟨s(x, y), (mem_edgeSet G).mpr hadj, ⟨x, hxA, Sym2.mem_mk_left x y⟩, ⟨y, hyAc, Sym2.mem_mk_right x y⟩⟩
  have hd1 : ∀ u : Fin m, 1 ≤ G.degree u := by
    intro u
    have hex : ∃ v : Fin m, v ≠ u := by
      by_cases hu0 : u.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
    obtain ⟨v, hvu⟩ := hex
    obtain ⟨w⟩ := hGc u v
    cases w with
    | nil => exact False.elim (hvu rfl)
    | @cons _ b _ hadj _ =>
      rw [← card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨b, (mem_neighborFinset G u b).mpr hadj⟩
  have hec := lexProd_edge_conn_ge (H := H) hm hn hlam1 hd1
  have hmin : min (1 * n ^ 2) (1 * n) = n := by
    have : n ≤ n ^ 2 := by nlinarith
    omega
  rwa [hmin] at hec

/-- For EVERY connected graph `G` (`m ≥ 2`) and EVERY graph `H` (`n ≥ 1`),
if `G[H]` is half-connected then `2 ^ (n + 1) ≤ (n + 2) * (m * n) ^ 2`. -/
theorem half_connected_lexProd_bound {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    {G : SimpleGraph (Fin m)} (hGc : G.Connected) {H : SimpleGraph (Fin n)}
    (hhalf : IsHalfConnected (lexProd G H)) :
    2 ^ (n + 1) ≤ (n + 2) * (m * n) ^ 2 := by
  have hec := connected_lexProd_edge_conn_ge hm hn hGc H
  have hmn : 2 ≤ m * n := by nlinarith
  by_contra hlt
  push Not at hlt
  exact (edge_conn_gt_half hmn hec hlt).2 hhalf

private lemma balanced_lexProd_ineq {n : ℕ} (hn : 22 ≤ n) :
    (n + 2) * (n * n) ^ 2 < 2 ^ (n + 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h22 : n < 22
    · have : n + 1 = 22 := by omega
      rw [this]; norm_num
    · have ih' := ih (by omega)
      have hpow : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by rw [pow_succ']
      rw [hpow]
      have hgrow : (n + 1 + 2) * ((n + 1) * (n + 1)) ^ 2 ≤ 2 * ((n + 2) * (n * n) ^ 2) := by
        have h1 : (n + 1 + 2) * ((n + 1) * (n + 1)) ^ 2 =
            n ^ 5 + 7 * n ^ 4 + 18 * n ^ 3 + 22 * n ^ 2 + 13 * n + 3 := by ring
        have h2 : 2 * ((n + 2) * (n * n) ^ 2) = 2 * n ^ 5 + 4 * n ^ 4 := by ring
        rw [h1, h2]
        have hn22 : 22 ≤ n := by omega
        have hsq : 22 * 22 ≤ n ^ 2 := by nlinarith
        have hcb : 22 * 22 * 22 ≤ n ^ 3 := by nlinarith
        have hq : 22 * 22 * 22 * 22 ≤ n ^ 4 := by nlinarith
        nlinarith
      omega

/-- No connected blow-up `G[H]` with `2 ≤ m ≤ n` and `22 ≤ n` is ever half-connected. -/
theorem half_balanced_lexProd_not_half {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) (hn : 22 ≤ n)
    {G : SimpleGraph (Fin m)} (hGc : G.Connected) (H : SimpleGraph (Fin n)) :
    ¬ IsHalfConnected (lexProd G H) := by
  intro hhalf
  have hb := half_connected_lexProd_bound hm (by omega) hGc hhalf
  have hsq : (m * n) ^ 2 ≤ (n * n) ^ 2 :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_right n hmn) 2
  have hb2 : 2 ^ (n + 1) ≤ (n + 2) * (n * n) ^ 2 :=
    le_trans hb (Nat.mul_le_mul_left _ hsq)
  have := balanced_lexProd_ineq hn
  omega

/-! ### Part 3: Strong products `G ⊠ H` and tensor (direct) products `G × H` -/

/-- Strong product `G ⊠ H` on `Fin (m * n)` indexed via `finProdFinEquiv`. -/
def strongProd {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) :
    SimpleGraph (Fin (m * n)) where
  Adj x y :=
    let p := finProdFinEquiv.symm x
    let q := finProdFinEquiv.symm y
    (p.1 = q.1 ∧ H.Adj p.2 q.2) ∨ (p.2 = q.2 ∧ G.Adj p.1 q.1) ∨ (G.Adj p.1 q.1 ∧ H.Adj p.2 q.2)
  symm := ⟨by
    intro x y h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr (Or.inl ⟨h1.symm, h2.symm⟩)
    · exact Or.inr (Or.inr ⟨h1.symm, h2.symm⟩)⟩
  loopless := ⟨by
    intro x h
    rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2.ne rfl
    · exact h2.ne rfl
    · exact h1.ne rfl⟩

/-- `G □ H ≤ G ⊠ H`. -/
theorem cartesianProd_le_strongProd {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) :
    cartesianProd G H ≤ strongProd G H := by
  intro x y h
  rcases h with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)

/-- `G ⊠ H ≤ G[H]`. -/
theorem strongProd_le_lexProd {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) :
    strongProd G H ≤ lexProd G H := by
  intro x y h
  rcases h with ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
  · exact Or.inr ⟨h1, h2⟩
  · exact Or.inl h2
  · exact Or.inl h1

/-- Edge-connectivity monotonicity for spanning supergraphs. -/
private lemma isEdgeConnected_mono {n k : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    (hle : G₁ ≤ G₂) (hec : IsEdgeConnected G₁ k) : IsEdgeConnected G₂ k := by
  intro A hAne hAne_univ
  have hsub : cutEdges G₁ A ⊆ cutEdges G₂ A := fun e ⟨he, hA, hAc⟩ =>
    ⟨edgeSet_mono hle he, hA, hAc⟩
  exact le_trans (hec A hAne hAne_univ) (Set.ncard_le_ncard hsub (Set.toFinite _))

/-- Xu–Yang edge-connectivity lower bound for strong products `G ⊠ H`. -/
theorem strongProd_edge_conn_ge {m n lamG lamH dG dH : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hlamG_pos : 0 < lamG) (hlamH_pos : 0 < lamH)
    {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
    (hlamG : IsEdgeConnected G lamG) (hlamH : IsEdgeConnected H lamH)
    (hdG : ∀ u : Fin m, dG ≤ G.degree u) (hdH : ∀ v : Fin n, dH ≤ H.degree v) :
    IsEdgeConnected (strongProd G H) (min (min (lamG * n) (lamH * m)) (dG + dH)) :=
  isEdgeConnected_mono (cartesianProd_le_strongProd G H)
    (cartesian_edge_conn_ge hm hn hlamG_pos hlamH_pos hlamG hlamH hdG hdH)

/-- Every half-connected strong product `G ⊠ H` satisfies the Xu–Yang logarithmic bound
`2 ^ (L + 1) ≤ (L + 2) * (m * n) ^ 2` where `L = min (min (lamG * n) (lamH * m)) (dG + dH)`. -/
theorem half_strongProd_bound {m n lamG lamH dG dH : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hlamG_pos : 0 < lamG) (hlamH_pos : 0 < lamH)
    {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
    (hlamG : IsEdgeConnected G lamG) (hlamH : IsEdgeConnected H lamH)
    (hdG : ∀ u : Fin m, dG ≤ G.degree u) (hdH : ∀ v : Fin n, dH ≤ H.degree v)
    (hhalf : IsHalfConnected (strongProd G H)) :
    2 ^ (min (min (lamG * n) (lamH * m)) (dG + dH) + 1) ≤
      (min (min (lamG * n) (lamH * m)) (dG + dH) + 2) * (m * n) ^ 2 := by
  have hec := strongProd_edge_conn_ge hm hn hlamG_pos hlamH_pos hlamG hlamH hdG hdH
  have hmn : 2 ≤ m * n := by nlinarith
  by_contra hlt
  push Not at hlt
  exact (edge_conn_gt_half hmn hec hlt).2 hhalf

/-- Tensor (direct / categorical) product `G × H` on `Fin (m * n)` indexed via `finProdFinEquiv`. -/
def tensorProd {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) :
    SimpleGraph (Fin (m * n)) where
  Adj x y :=
    let p := finProdFinEquiv.symm x
    let q := finProdFinEquiv.symm y
    G.Adj p.1 q.1 ∧ H.Adj p.2 q.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- If `G` is bipartite, then `G × H` is bipartite for EVERY graph `H`. -/
theorem tensorProd_bipartite_left {m n : ℕ} {G : SimpleGraph (Fin m)}
    (hG : IsBipartite G) (H : SimpleGraph (Fin n)) :
    IsBipartite (tensorProd G H) := by
  obtain ⟨c, hc⟩ := hG
  exact ⟨fun x => c (finProdFinEquiv.symm x).1, fun _ _ hxy => hc _ _ hxy.1⟩

/-- If `H` is bipartite, then `G × H` is bipartite for EVERY graph `G`. -/
theorem tensorProd_bipartite_right {m n : ℕ} (G : SimpleGraph (Fin m))
    {H : SimpleGraph (Fin n)} (hH : IsBipartite H) :
    IsBipartite (tensorProd G H) := by
  obtain ⟨c, hc⟩ := hH
  exact ⟨fun x => c (finProdFinEquiv.symm x).2, fun _ _ hxy => hc _ _ hxy.2⟩

/-- No tensor (direct) product `G × H` of order `m * n ≥ 3` with at least one bipartite
factor is half-connected. -/
theorem bipartite_tensorProd_not_half {m n : ℕ} (hmn : 3 ≤ m * n)
    {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
    (hbip : IsBipartite G ∨ IsBipartite H) :
    ¬ IsHalfConnected (tensorProd G H) := by
  rcases hbip with hG | hH
  · exact bipartite_not_half hmn (tensorProd_bipartite_left hG H)
  · exact bipartite_not_half hmn (tensorProd_bipartite_right G hH)

end OMA.S_half_connected_spanning_subgraphs.JoinAndBlowup
