import Core

/-! Universal no-self-nesting theorem for arbitrary `t`-terminal reliability-preserving
gadgets in Philip Weiss's half-connected spanning subgraph problem (MathOverflow 516850).

For any finite simple graph `G : SimpleGraph (Fin n)` and boundary terminal set
`B : Finset (Fin n)`, define `TouchesBoundary H B` to mean that every vertex of `Fin n`
is reachable in `H` from at least one terminal in `B`, and let `touchCount G B` be the
number of spanning subgraphs `H ≤ G` satisfying `TouchesBoundary H B` (the numerator of
the total boundary-touching reliability `R_touch(G, B) = touchCount G B / 2 ^ |E(G)|`).

Main results:
* `touchCount_singleton_eq_connectingCount`: for any `r : Fin n`,
  `touchCount G {r} = connectingCount G`.
* `touchCount_eq_sum_stateCount`: `touchCount G (univ.image b)` is the sum of the
  exact boundary-partition counts `stateCount G b R` over all terminal-connectivity
  relations `R : Fin t → Fin t → Bool`.
* `exists_separating_touch`: every graph `F` with `TouchesBoundary F B` contains a
  spanning subgraph `T ≤ F` with `TouchesBoundary T B` in which no two distinct
  terminals of `B` are connected (a rooted spanning forest rooted at `B`).
* `selfNesting_touchCount_le`: whenever `F₁` embeds into `F₂` as a `SelfNesting`
  (no edges of `F₂` outside `emb(F₁)` touch any strictly internal vertex `emb x`, `x ∉ B₁`,
  and `B₂` contains no strictly internal vertex `emb x`, `x ∉ B₁`),
  `touchCount F₂ B₂ * 2 ^ |E(F₁)| ≤ touchCount F₁ B₁ * 2 ^ |E(F₂)|`.
* `selfNesting_touchCount_gap` and `selfNesting_touchCount_lt`: if moreover
  `TouchesBoundary F₁ B₁`, `n₁ < n₂`, and `B₂.card ≤ B₁.card`, then
  `touchCount F₂ B₂ * 2 ^ |E(F₁)| + 2 ^ |E(F₁)| ≤ touchCount F₁ B₁ * 2 ^ |E(F₂)|`
  (strictly lower boundary-touching reliability: `R_touch(F₂, B₂) ≤ R_touch(F₁, B₁) - 2^(-|E(F₂)|)`).
* `no_self_nesting_reliability_twin`: NO `t`-terminal reliability twin `(F₁, b₁), (F₂, b₂)`
  with `n₁ < n₂` and `TouchesBoundary F₁ (univ.image b₁)` can ever self-nest.
* `selfNesting_singleton_rel_lt` and `no_self_nesting_half_cut_vertex`: `t = 1`
  corollaries showing strict reliability drop across any cut-vertex extension and
  excluding half-connected extensions of a half-connected graph across a single cut-vertex. -/
namespace OMA.S_half_connected_spanning_subgraphs.NoSelfNesting
open SimpleGraph Finset
open scoped Classical

/-! ### Part 1: Boundary-touching reliability and `t`-terminal partition states -/

/-- A spanning subgraph `H` touches a boundary set `B` if every vertex can reach
at least one vertex of `B` in `H`. -/
def TouchesBoundary {n : ℕ} (H : SimpleGraph (Fin n)) (B : Finset (Fin n)) : Prop :=
  ∀ v : Fin n, ∃ b ∈ B, H.Reachable v b

/-- Number of spanning subgraphs `H ≤ G` in which every vertex reaches `B`. -/
noncomputable def touchCount {n : ℕ} (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) : ℕ :=
  {H : SimpleGraph (Fin n) | H ≤ G ∧ TouchesBoundary H B}.ncard

/-- Number of boundary-touching spanning subgraphs `H ≤ G` realizing the exact
terminal-reachability indicator `R : Fin t → Fin t → Bool` on `b : Fin t ↪ Fin n`. -/
noncomputable def stateCount {n t : ℕ} (G : SimpleGraph (Fin n)) (b : Fin t ↪ Fin n)
    (R : Fin t → Fin t → Bool) : ℕ :=
  {H : SimpleGraph (Fin n) |
    H ≤ G ∧ TouchesBoundary H (Finset.univ.image b) ∧
    ∀ i j : Fin t, H.Reachable (b i) (b j) ↔ R i j = true}.ncard

/-- Two `t`-terminal gadgets `(F₁, b₁)` and `(F₂, b₂)` are reliability twins if they
induce identical probability distributions over all terminal-connectivity states. -/
def IsReliabilityTwin {n₁ n₂ t : ℕ} (F₁ : SimpleGraph (Fin n₁)) (b₁ : Fin t ↪ Fin n₁)
    (F₂ : SimpleGraph (Fin n₂)) (b₂ : Fin t ↪ Fin n₂) : Prop :=
  ∀ R : Fin t → Fin t → Bool,
    stateCount F₁ b₁ R * 2 ^ F₂.edgeSet.ncard = stateCount F₂ b₂ R * 2 ^ F₁.edgeSet.ncard

/-- For a singleton boundary `{r}`, `TouchesBoundary H {r}` is equivalent to `H.Connected`. -/
lemma touchesBoundary_singleton_iff {n : ℕ} (H : SimpleGraph (Fin n)) (r : Fin n) :
    TouchesBoundary H {r} ↔ H.Connected := by
  constructor
  · intro h
    have : Nonempty (Fin n) := ⟨r⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨b₁, hb₁, hu⟩ := h u
    obtain ⟨b₂, hb₂, hv⟩ := h v
    rw [mem_singleton.mp hb₁] at hu
    rw [mem_singleton.mp hb₂] at hv
    exact hu.trans hv.symm
  · intro h v
    exact ⟨r, mem_singleton_self r, h v r⟩

/-- For any single terminal `r : Fin n`, `touchCount G {r} = connectingCount G`. -/
theorem touchCount_singleton_eq_connectingCount {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) :
    touchCount G {r} = connectingCount G := by
  unfold touchCount connectingCount
  congr 1
  ext H
  simp [touchesBoundary_singleton_iff]

/-- The total boundary-touching count is the sum of `stateCount` over all terminal
connectivity relations `R : Fin t → Fin t → Bool`. -/
theorem touchCount_eq_sum_stateCount {n t : ℕ} (G : SimpleGraph (Fin n)) (b : Fin t ↪ Fin n) :
    touchCount G (Finset.univ.image b) = ∑ R : Fin t → Fin t → Bool, stateCount G b R := by
  let S : Finset (SimpleGraph (Fin n)) :=
    Finset.univ.filter fun H => H ≤ G ∧ TouchesBoundary H (Finset.univ.image b)
  let f : SimpleGraph (Fin n) → (Fin t → Fin t → Bool) :=
    fun H i j => decide (H.Reachable (b i) (b j))
  have hS : touchCount G (Finset.univ.image b) = S.card := by
    unfold touchCount
    rw [← Set.ncard_coe_finset S]
    congr 1
    ext H
    simp [S]
  rw [hS, Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun R _ => ?_
  unfold stateCount
  rw [← Set.ncard_coe_finset]
  congr 1
  ext H
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, S, f]
  constructor
  · rintro ⟨⟨hle, htb⟩, hR⟩
    refine ⟨hle, htb, fun i j => ?_⟩
    have hEq := congrFun (congrFun hR i) j
    rw [← hEq]
    simp
  · rintro ⟨hle, htb, hiff⟩
    refine ⟨⟨hle, htb⟩, ?_⟩
    funext i j
    by_cases hr : H.Reachable (b i) (b j)
    · simp [hr, (hiff i j).mp hr]
    · have hfalse : R i j = false := by
        cases hval : R i j
        · rfl
        · exact False.elim (hr ((hiff i j).mpr hval))
      simp [hr, hfalse]

/-- Reliability twins necessarily have identical total boundary-touching reliability. -/
theorem reliabilityTwin_touchCount_eq {n₁ n₂ t : ℕ}
    {F₁ : SimpleGraph (Fin n₁)} {b₁ : Fin t ↪ Fin n₁}
    {F₂ : SimpleGraph (Fin n₂)} {b₂ : Fin t ↪ Fin n₂}
    (htwin : IsReliabilityTwin F₁ b₁ F₂ b₂) :
    touchCount F₁ (Finset.univ.image b₁) * 2 ^ F₂.edgeSet.ncard =
      touchCount F₂ (Finset.univ.image b₂) * 2 ^ F₁.edgeSet.ncard := by
  rw [touchCount_eq_sum_stateCount, touchCount_eq_sum_stateCount,
    Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun R _ => htwin R

/-! ### Part 2: Rooted separating forest lemma -/

private lemma reachable_deleteEdge_of_not_mem_support {n : ℕ} {T : SimpleGraph (Fin n)}
    {x w u v : Fin n} (p : T.Walk u v) (hx : x ∉ p.support) :
    (T.deleteEdges {s(x, w)}).Reachable u v := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons a b c hadj q ih =>
    simp only [Walk.support_cons, List.mem_cons, not_or] at hx
    have hax : a ≠ x := Ne.symm hx.1
    have hbx : b ≠ x := fun h => hx.2 (h ▸ Walk.start_mem_support q)
    have hne : s(a, b) ≠ s(x, w) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact hax rfl
      · exact hbx rfl
    have hadj' : (T.deleteEdges {s(x, w)}).Adj a b :=
      deleteEdges_adj.mpr ⟨hadj, by simpa using hne⟩
    exact hadj'.reachable.trans (ih hx.2)

private lemma touchesBoundary_delete_first_edge {n : ℕ} {T : SimpleGraph (Fin n)}
    {B : Finset (Fin n)} {x w y : Fin n} (hxB : x ∈ B) (hyB : y ∈ B)
    (hwy : (T.deleteEdges {s(x, w)}).Reachable w y)
    (hT : TouchesBoundary T B) :
    TouchesBoundary (T.deleteEdges {s(x, w)}) B := by
  intro v
  obtain ⟨b, hbB, hvb⟩ := hT v
  obtain ⟨q⟩ := hvb
  induction q with
  | nil => exact ⟨_, hbB, Reachable.refl _⟩
  | @cons a c d hadj q' ih =>
    by_cases he : s(a, c) = s(x, w)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨a, hxB, Reachable.refl _⟩
      · exact ⟨y, hyB, hwy⟩
    · obtain ⟨b', hb'B, hcb'⟩ := ih hbB
      have hadj' : (T.deleteEdges {s(x, w)}).Adj a c :=
        deleteEdges_adj.mpr ⟨hadj, by simpa using he⟩
      exact ⟨b', hb'B, hadj'.reachable.trans hcb'⟩

/-- Every graph `F` whose vertices all reach `B` contains a spanning subgraph `T ≤ F`
whose vertices all reach `B` and in which no two distinct vertices of `B` are connected. -/
theorem exists_separating_touch {n : ℕ} {F : SimpleGraph (Fin n)} {B : Finset (Fin n)}
    (hF : TouchesBoundary F B) :
    ∃ T : SimpleGraph (Fin n),
      T ≤ F ∧ TouchesBoundary T B ∧ ∀ x ∈ B, ∀ y ∈ B, T.Reachable x y → x = y := by
  have hex : ∃ m : ℕ, ∃ T : SimpleGraph (Fin n), T ≤ F ∧ TouchesBoundary T B ∧ T.edgeSet.ncard = m :=
    ⟨F.edgeSet.ncard, F, le_rfl, hF, rfl⟩
  let m₀ := Nat.find hex
  obtain ⟨T, hTle, hTtouch, hTcard⟩ := Nat.find_spec hex
  refine ⟨T, hTle, hTtouch, ?_⟩
  intro x hxB y hyB hxy
  by_contra hne
  obtain ⟨p, hp⟩ := hxy.exists_isPath
  cases p with
  | nil => exact hne rfl
  | @cons _ w _ hadj p' =>
    have hnodup := hp.support_nodup
    simp only [Walk.support_cons, List.nodup_cons] at hnodup
    have hwy : (T.deleteEdges {s(x, w)}).Reachable w y :=
      reachable_deleteEdge_of_not_mem_support p' hnodup.1
    let T' := T.deleteEdges {s(x, w)}
    have hT'le : T' ≤ F := le_trans (deleteEdges_le _) hTle
    have hT'touch : TouchesBoundary T' B :=
      touchesBoundary_delete_first_edge hxB hyB hwy hTtouch
    have he_mem : s(x, w) ∈ T.edgeSet := (mem_edgeSet T).mpr hadj
    have hlt : T'.edgeSet.ncard < m₀ := by
      dsimp only [m₀]
      rw [← hTcard]
      have hss : T'.edgeSet ⊂ T.edgeSet := by
        rw [edgeSet_deleteEdges]
        refine ⟨Set.sdiff_subset, fun hsub => ?_⟩
        exact (hsub he_mem).2 rfl
      exact Set.ncard_lt_ncard hss (Set.toFinite _)
    exact Nat.find_min hex hlt ⟨T', hT'le, hT'touch, rfl⟩

/-! ### Part 3: Universal `t`-terminal self-nesting obstruction -/

/-- A `SelfNesting` embeds a boundary graph `(F₁, B₁)` into a larger boundary graph
`(F₂, B₂)` so that:
1. every edge of `F₁` maps to an edge of `F₂` (`map_adj`);
2. no edge of `F₂` outside `emb(F₁)` is incident to any strictly internal vertex
   `emb x` with `x ∉ B₁` (`internal_closed`);
3. no new boundary terminal in `B₂` lies in the strict interior `emb(V(F₁) \ B₁)`
   (`disjoint_internal`).

Arbitrary extra edges between `emb(B₁)` and the rest of `F₂` (and even inside `emb(B₁)`)
are permitted, and `B₂` may overlap `emb(B₁)` arbitrarily. -/
structure SelfNesting {n₁ n₂ : ℕ} (F₁ : SimpleGraph (Fin n₁)) (B₁ : Finset (Fin n₁))
    (F₂ : SimpleGraph (Fin n₂)) (B₂ : Finset (Fin n₂)) where
  emb : Fin n₁ ↪ Fin n₂
  map_adj : ∀ x y : Fin n₁, F₁.Adj x y → F₂.Adj (emb x) (emb y)
  internal_closed : ∀ x : Fin n₁, x ∉ B₁ → ∀ w : Fin n₂, F₂.Adj (emb x) w →
    ∃ y : Fin n₁, w = emb y ∧ F₁.Adj x y
  disjoint_internal : ∀ x : Fin n₁, x ∉ B₁ → emb x ∉ B₂

section NestingProof

variable {n₁ n₂ : ℕ} {F₁ : SimpleGraph (Fin n₁)} {B₁ : Finset (Fin n₁)}
  {F₂ : SimpleGraph (Fin n₂)} {B₂ : Finset (Fin n₂)}

/-- Edge set of the embedded copy of `F₁` inside `F₂`. -/
private def embeddedEdges (S : SelfNesting F₁ B₁ F₂ B₂) : Set (Sym2 (Fin n₂)) :=
  Sym2.map S.emb '' F₁.edgeSet

/-- Edge set of `F₂` outside the embedded copy of `F₁`. -/
private def outerEdges (S : SelfNesting F₁ B₁ F₂ B₂) : Set (Sym2 (Fin n₂)) :=
  F₂.edgeSet \ embeddedEdges S

private lemma embeddedEdges_subset (S : SelfNesting F₁ B₁ F₂ B₂) :
    embeddedEdges S ⊆ F₂.edgeSet := by
  rintro _ ⟨e, he, rfl⟩
  induction e using Sym2.ind with
  | _ x y => exact (mem_edgeSet F₂).mpr (S.map_adj x y ((mem_edgeSet F₁).mp he))

private lemma embeddedEdges_ncard (S : SelfNesting F₁ B₁ F₂ B₂) :
    (embeddedEdges S).ncard = F₁.edgeSet.ncard := by
  unfold embeddedEdges
  exact Set.ncard_image_of_injective F₁.edgeSet (Sym2.map.injective S.emb.injective)

private lemma edgeSet_ncard_eq_add_outer (S : SelfNesting F₁ B₁ F₂ B₂) :
    F₂.edgeSet.ncard = F₁.edgeSet.ncard + (outerEdges S).ncard := by
  have hunion : embeddedEdges S ∪ outerEdges S = F₂.edgeSet :=
    Set.union_sdiff_cancel (embeddedEdges_subset S)
  have hdisj : Disjoint (embeddedEdges S) (outerEdges S) :=
    disjoint_sdiff_self_right
  rw [← hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    embeddedEdges_ncard]

/-- Pull back a spanning subgraph `H ≤ F₂` to the embedded copy of `F₁`. -/
private def restrictInner (S : SelfNesting F₁ B₁ F₂ B₂) (H : SimpleGraph (Fin n₂)) :
    SimpleGraph (Fin n₁) where
  Adj x y := F₁.Adj x y ∧ H.Adj (S.emb x) (S.emb y)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h => F₁.loopless.irrefl x h.1⟩

private lemma restrictInner_le (S : SelfNesting F₁ B₁ F₂ B₂) (H : SimpleGraph (Fin n₂)) :
    restrictInner S H ≤ F₁ :=
  fun _ _ h => h.1

/-- Push a spanning subgraph `T ≤ F₁` into `F₂` with empty outer edge set. -/
private def pushInner (S : SelfNesting F₁ B₁ F₂ B₂) (T : SimpleGraph (Fin n₁)) :
    SimpleGraph (Fin n₂) where
  Adj u v := ∃ x y : Fin n₁, u = S.emb x ∧ v = S.emb y ∧ T.Adj x y
  symm := ⟨fun _ _ => by
    rintro ⟨x, y, rfl, rfl, h⟩
    exact ⟨y, x, rfl, rfl, h.symm⟩⟩
  loopless := ⟨fun _ => by
    rintro ⟨x, y, hx, hy, h⟩
    have hxy : x = y := S.emb.injective (hx.symm.trans hy)
    exact T.loopless.irrefl x (hxy ▸ h)⟩

private lemma pushInner_le (S : SelfNesting F₁ B₁ F₂ B₂) {T : SimpleGraph (Fin n₁)}
    (hT : T ≤ F₁) : pushInner S T ≤ F₂ := by
  rintro u v ⟨x, y, rfl, rfl, h⟩
  exact S.map_adj x y (hT h)

private lemma pushInner_edgeSet (S : SelfNesting F₁ B₁ F₂ B₂) (T : SimpleGraph (Fin n₁)) :
    (pushInner S T).edgeSet = Sym2.map S.emb '' T.edgeSet := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [mem_edgeSet, pushInner, Set.mem_image]
    constructor
    · rintro ⟨x, y, rfl, rfl, h⟩
      exact ⟨s(x, y), (mem_edgeSet T).mpr h, rfl⟩
    · rintro ⟨e', he', heq⟩
      induction e' using Sym2.ind with
      | _ x y =>
        have hadj : T.Adj x y := (mem_edgeSet T).mp he'
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨x, y, rfl, rfl, hadj⟩
        · exact ⟨y, x, rfl, rfl, hadj.symm⟩

private lemma restrictInner_pushInner (S : SelfNesting F₁ B₁ F₂ B₂)
    {T : SimpleGraph (Fin n₁)} (hT : T ≤ F₁) :
    restrictInner S (pushInner S T) = T := by
  ext x y
  constructor
  · rintro ⟨_, a, b, ha, hb, hab⟩
    have hxa : x = a := S.emb.injective ha
    have hyb : y = b := S.emb.injective hb
    rwa [hxa, hyb]
  · intro h
    exact ⟨hT h, x, y, rfl, rfl, h⟩

private lemma pushInner_inter_outer (S : SelfNesting F₁ B₁ F₂ B₂)
    {T : SimpleGraph (Fin n₁)} (hT : T ≤ F₁) :
    (pushInner S T).edgeSet ∩ outerEdges S = ∅ := by
  ext e
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro h1 h2
  rw [pushInner_edgeSet] at h1
  obtain ⟨e', he', rfl⟩ := h1
  exact h2.2 ⟨e', edgeSet_mono hT he', rfl⟩

private lemma walk_in_restrictInner_of_walk {S : SelfNesting F₁ B₁ F₂ B₂}
    {H : SimpleGraph (Fin n₂)} (hH : H ≤ F₂)
    {u v : Fin n₂} (q : H.Walk u v) (hv : ∀ z : Fin n₁, z ∉ B₁ → v ≠ S.emb z) :
    ∀ x : Fin n₁, x ∉ B₁ → u = S.emb x → ∃ b₁ ∈ B₁, (restrictInner S H).Reachable x b₁ := by
  induction q with
  | nil =>
    intro x hx hu
    exact False.elim (hv x hx hu)
  | @cons a b c hadj q' ih =>
    intro x hx hu
    subst hu
    obtain ⟨y, rfl, hxyF₁⟩ := S.internal_closed x hx b (hH hadj)
    have hxyR : (restrictInner S H).Adj x y := ⟨hxyF₁, hadj⟩
    by_cases hy : y ∈ B₁
    · exact ⟨y, hy, hxyR.reachable⟩
    · obtain ⟨b₁, hb₁, hyb₁⟩ := ih hv y hy rfl
      exact ⟨b₁, hb₁, hxyR.reachable.trans hyb₁⟩

/-- Any spanning subgraph `H ≤ F₂` touching `B₂` restricts on `emb(F₁)` to a spanning
subgraph `restrictInner S H ≤ F₁` touching `B₁`. -/
private lemma touchesBoundary_restrictInner {S : SelfNesting F₁ B₁ F₂ B₂}
    {H : SimpleGraph (Fin n₂)} (hH : H ≤ F₂) (hHtouch : TouchesBoundary H B₂) :
    TouchesBoundary (restrictInner S H) B₁ := by
  intro x
  by_cases hx : x ∈ B₁
  · exact ⟨x, hx, Reachable.refl x⟩
  · obtain ⟨b₂, hb₂, hreach⟩ := hHtouch (S.emb x)
    obtain ⟨q⟩ := hreach
    refine walk_in_restrictInner_of_walk hH q ?_ x hx rfl
    intro z hz hEq
    exact S.disjoint_internal z hz (hEq ▸ hb₂)

private lemma decomp_injective (S : SelfNesting F₁ B₁ F₂ B₂)
    {H H' : SimpleGraph (Fin n₂)} (hH : H ≤ F₂) (hH' : H' ≤ F₂)
    (h1 : restrictInner S H = restrictInner S H')
    (h2 : H.edgeSet ∩ outerEdges S = H'.edgeSet ∩ outerEdges S) :
    H = H' := by
  apply SimpleGraph.edgeSet_injective
  ext e
  by_cases hmem : e ∈ embeddedEdges S
  · obtain ⟨e', he', rfl⟩ := hmem
    induction e' using Sym2.ind with
    | _ x y =>
      have hF₁ : F₁.Adj x y := (mem_edgeSet F₁).mp he'
      have hAdj : (restrictInner S H).Adj x y ↔ (restrictInner S H').Adj x y := by rw [h1]
      simp only [mem_edgeSet, Sym2.map_mk]
      constructor
      · intro h; exact (hAdj.mp ⟨hF₁, h⟩).2
      · intro h; exact (hAdj.mpr ⟨hF₁, h⟩).2
  · constructor
    · intro he
      have hO : e ∈ outerEdges S := ⟨edgeSet_mono hH he, hmem⟩
      have : e ∈ H'.edgeSet ∩ outerEdges S := h2 ▸ ⟨he, hO⟩
      exact this.1
    · intro he
      have hO : e ∈ outerEdges S := ⟨edgeSet_mono hH' he, hmem⟩
      have : e ∈ H.edgeSet ∩ outerEdges S := h2.symm ▸ ⟨he, hO⟩
      exact this.1

private lemma walk_pushInner (S : SelfNesting F₁ B₁ F₂ B₂) (T : SimpleGraph (Fin n₁))
    {u v : Fin n₂} (q : (pushInner S T).Walk u v) :
    ∀ x : Fin n₁, u = S.emb x → ∃ y : Fin n₁, v = S.emb y ∧ T.Reachable x y := by
  induction q with
  | nil =>
    intro x hu
    exact ⟨x, hu, Reachable.refl x⟩
  | @cons a b c hadj q' ih =>
    intro x hu
    subst hu
    obtain ⟨a', b', ha, hb, hab⟩ := hadj
    have hxa : x = a' := S.emb.injective ha
    subst hxa
    obtain ⟨y, hv, hreach⟩ := ih b' hb
    exact ⟨y, hv, hab.reachable.trans hreach⟩

private lemma walk_pushInner_outside (S : SelfNesting F₁ B₁ F₂ B₂) (T : SimpleGraph (Fin n₁))
    {u v : Fin n₂} (q : (pushInner S T).Walk u v) (hu : ∀ x : Fin n₁, u ≠ S.emb x) :
    v = u := by
  cases q with
  | nil => rfl
  | cons hadj _ =>
    obtain ⟨x, _, hx, _, _⟩ := hadj
    exact False.elim (hu x hx)

private lemma not_touchesBoundary_pushInner_separating (S : SelfNesting F₁ B₁ F₂ B₂)
    (hn : n₁ < n₂) (hB : B₂.card ≤ B₁.card)
    {T : SimpleGraph (Fin n₁)} (hsep : ∀ x ∈ B₁, ∀ y ∈ B₁, T.Reachable x y → x = y) :
    ¬ TouchesBoundary (pushInner S T) B₂ := by
  intro htouch
  let U : Finset (Fin n₂) := Finset.univ.image S.emb
  by_cases hex : ∃ w : Fin n₂, w ∉ B₂ ∧ w ∉ U
  · obtain ⟨w, hwB₂, hwU⟩ := hex
    obtain ⟨b₂, hb₂, ⟨q⟩⟩ := htouch w
    have hnout : ∀ x : Fin n₁, w ≠ S.emb x := fun x h =>
      hwU (mem_image.mpr ⟨x, mem_univ x, h.symm⟩)
    have hbw : b₂ = w := walk_pushInner_outside S T q hnout
    exact hwB₂ (hbw ▸ hb₂)
  · push Not at hex
    have hUc_sub : Uᶜ ⊆ B₂ := by
      intro w hw
      by_contra hwB₂
      exact (mem_compl.mp hw) (hex w hwB₂)
    have hUcard : U.card = n₁ := by
      rw [card_image_of_injective _ S.emb.injective, card_univ, Fintype.card_fin]
    have hUccard : Uᶜ.card = n₂ - n₁ := by
      rw [card_compl, hUcard, Fintype.card_fin]
    have hdisj : Disjoint (B₂ ∩ U) Uᶜ :=
      Disjoint.mono_left inter_subset_right disjoint_compl_right
    have hunion : (B₂ ∩ U) ∪ Uᶜ = B₂ := by
      ext w
      simp only [mem_union, mem_inter, mem_compl]
      constructor
      · rintro (⟨h1, _⟩ | h2)
        · exact h1
        · exact hUc_sub (mem_compl.mpr h2)
      · intro hw
        by_cases hU : w ∈ U
        · exact Or.inl ⟨hw, hU⟩
        · exact Or.inr hU
    have hcard_eq : (B₂ ∩ U).card + Uᶜ.card = B₂.card := by
      rw [← card_union_of_disjoint hdisj, hunion]
    have hB₁img : (B₁.image S.emb).card = B₁.card :=
      card_image_of_injective _ S.emb.injective
    have hlt : (B₂ ∩ U).card < (B₁.image S.emb).card := by
      rw [hB₁img]
      omega
    have hnot_sub : ¬ B₁.image S.emb ⊆ B₂ ∩ U := fun hsub =>
      not_le_of_gt hlt (card_le_card hsub)
    rw [Finset.not_subset] at hnot_sub
    obtain ⟨u, huImg, huNot⟩ := hnot_sub
    obtain ⟨b₁, hb₁, rfl⟩ := mem_image.mp huImg
    have hnotB₂ : S.emb b₁ ∉ B₂ := fun hB₂mem =>
      huNot (mem_inter.mpr ⟨hB₂mem, mem_image.mpr ⟨b₁, mem_univ b₁, rfl⟩⟩)
    obtain ⟨b₂, hb₂, ⟨q⟩⟩ := htouch (S.emb b₁)
    obtain ⟨y, rfl, hreach⟩ := walk_pushInner S T q b₁ rfl
    have hyB₁ : y ∈ B₁ := by
      by_contra hyNot
      exact S.disjoint_internal y hyNot hb₂
    have heq : b₁ = y := hsep b₁ hb₁ y hyB₁ hreach
    exact hnotB₂ (heq ▸ hb₂)

/-- Universal upper bound: any self-nesting `(F₁, B₁) ↪ (F₂, B₂)` cannot increase
boundary-touching reliability `R_touch(F, B) = touchCount F B / 2 ^ |E(F)|`. -/
theorem selfNesting_touchCount_le (S : SelfNesting F₁ B₁ F₂ B₂) :
    touchCount F₂ B₂ * 2 ^ F₁.edgeSet.ncard ≤ touchCount F₁ B₁ * 2 ^ F₂.edgeSet.ncard := by
  let D : Set (SimpleGraph (Fin n₂)) := {H | H ≤ F₂ ∧ TouchesBoundary H B₂}
  let A : Set (SimpleGraph (Fin n₁)) := {H₁ | H₁ ≤ F₁ ∧ TouchesBoundary H₁ B₁}
  let P : Set (SimpleGraph (Fin n₁) × Set (Sym2 (Fin n₂))) := A ×ˢ Set.powerset (outerEdges S)
  let φ : SimpleGraph (Fin n₂) → SimpleGraph (Fin n₁) × Set (Sym2 (Fin n₂)) :=
    fun H => (restrictInner S H, H.edgeSet ∩ outerEdges S)
  have hsub : φ '' D ⊆ P := by
    rintro _ ⟨H, ⟨hHle, hHtouch⟩, rfl⟩
    exact ⟨⟨restrictInner_le S H, touchesBoundary_restrictInner hHle hHtouch⟩,
      Set.inter_subset_right⟩
  have hinj : Set.InjOn φ D := by
    intro H hH H' hH' heq
    have hp := Prod.mk.inj heq
    exact decomp_injective S hH.1 hH'.1 hp.1 hp.2
  have hPcard : P.ncard = touchCount F₁ B₁ * 2 ^ (outerEdges S).ncard := by
    change (A ×ˢ Set.powerset (outerEdges S)).ncard = _
    rw [Set.ncard_prod, Set.ncard_powerset]
    rfl
  have hDle : touchCount F₂ B₂ ≤ touchCount F₁ B₁ * 2 ^ (outerEdges S).ncard := by
    calc touchCount F₂ B₂ = D.ncard := rfl
      _ = (φ '' D).ncard := (hinj.ncard_image).symm
      _ ≤ P.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = touchCount F₁ B₁ * 2 ^ (outerEdges S).ncard := hPcard
  rw [edgeSet_ncard_eq_add_outer S, pow_add]
  calc touchCount F₂ B₂ * 2 ^ F₁.edgeSet.ncard
      ≤ (touchCount F₁ B₁ * 2 ^ (outerEdges S).ncard) * 2 ^ F₁.edgeSet.ncard :=
        Nat.mul_le_mul_right _ hDle
    _ = touchCount F₁ B₁ * (2 ^ F₁.edgeSet.ncard * 2 ^ (outerEdges S).ncard) := by ring

/-- Universal quantitative gap: if `F₁` touches `B₁`, `n₁ < n₂`, and `B₂.card ≤ B₁.card`,
then any self-nesting `(F₁, B₁) ↪ (F₂, B₂)` strictly drops boundary-touching reliability
by at least `2 ^ (-|E(F₂)|)`:
`touchCount F₂ B₂ * 2 ^ |E(F₁)| + 2 ^ |E(F₁)| ≤ touchCount F₁ B₁ * 2 ^ |E(F₂)|`. -/
theorem selfNesting_touchCount_gap (S : SelfNesting F₁ B₁ F₂ B₂)
    (hF₁ : TouchesBoundary F₁ B₁) (hn : n₁ < n₂) (hB : B₂.card ≤ B₁.card) :
    touchCount F₂ B₂ * 2 ^ F₁.edgeSet.ncard + 2 ^ F₁.edgeSet.ncard ≤
      touchCount F₁ B₁ * 2 ^ F₂.edgeSet.ncard := by
  let D : Set (SimpleGraph (Fin n₂)) := {H | H ≤ F₂ ∧ TouchesBoundary H B₂}
  let A : Set (SimpleGraph (Fin n₁)) := {H₁ | H₁ ≤ F₁ ∧ TouchesBoundary H₁ B₁}
  let P : Set (SimpleGraph (Fin n₁) × Set (Sym2 (Fin n₂))) := A ×ˢ Set.powerset (outerEdges S)
  let φ : SimpleGraph (Fin n₂) → SimpleGraph (Fin n₁) × Set (Sym2 (Fin n₂)) :=
    fun H => (restrictInner S H, H.edgeSet ∩ outerEdges S)
  have hsub : φ '' D ⊆ P := by
    rintro _ ⟨H, ⟨hHle, hHtouch⟩, rfl⟩
    exact ⟨⟨restrictInner_le S H, touchesBoundary_restrictInner hHle hHtouch⟩,
      Set.inter_subset_right⟩
  have hinj : Set.InjOn φ D := by
    intro H hH H' hH' heq
    have hp := Prod.mk.inj heq
    exact decomp_injective S hH.1 hH'.1 hp.1 hp.2
  obtain ⟨T, hTle, hTtouch, hTsep⟩ := exists_separating_touch hF₁
  have hmemP : (T, (∅ : Set (Sym2 (Fin n₂)))) ∈ P :=
    ⟨⟨hTle, hTtouch⟩, Set.empty_subset _⟩
  have hnotmem : (T, (∅ : Set (Sym2 (Fin n₂)))) ∉ φ '' D := by
    rintro ⟨H, ⟨hHle, hHtouch⟩, heq⟩
    have hp := Prod.mk.inj heq
    have h1 : restrictInner S H = restrictInner S (pushInner S T) := by
      rw [restrictInner_pushInner S hTle]
      exact hp.1
    have h2 : H.edgeSet ∩ outerEdges S = (pushInner S T).edgeSet ∩ outerEdges S := by
      rw [pushInner_inter_outer S hTle]
      exact hp.2
    have hHeq : H = pushInner S T := decomp_injective S hHle (pushInner_le S hTle) h1 h2
    exact not_touchesBoundary_pushInner_separating S hn hB hTsep (hHeq ▸ hHtouch)
  have hss : φ '' D ⊂ P := ⟨hsub, fun hPsub => hnotmem (hPsub hmemP)⟩
  have hPcard : P.ncard = touchCount F₁ B₁ * 2 ^ (outerEdges S).ncard := by
    change (A ×ˢ Set.powerset (outerEdges S)).ncard = _
    rw [Set.ncard_prod, Set.ncard_powerset]
    rfl
  have hDlt : touchCount F₂ B₂ < touchCount F₁ B₁ * 2 ^ (outerEdges S).ncard := by
    calc touchCount F₂ B₂ = D.ncard := rfl
      _ = (φ '' D).ncard := (hinj.ncard_image).symm
      _ < P.ncard := Set.ncard_lt_ncard hss (Set.toFinite _)
      _ = touchCount F₁ B₁ * 2 ^ (outerEdges S).ncard := hPcard
  have hDsucc : touchCount F₂ B₂ + 1 ≤ touchCount F₁ B₁ * 2 ^ (outerEdges S).ncard := hDlt
  rw [edgeSet_ncard_eq_add_outer S, pow_add]
  calc touchCount F₂ B₂ * 2 ^ F₁.edgeSet.ncard + 2 ^ F₁.edgeSet.ncard
      = (touchCount F₂ B₂ + 1) * 2 ^ F₁.edgeSet.ncard := by ring
    _ ≤ (touchCount F₁ B₁ * 2 ^ (outerEdges S).ncard) * 2 ^ F₁.edgeSet.ncard :=
        Nat.mul_le_mul_right _ hDsucc
    _ = touchCount F₁ B₁ * (2 ^ F₁.edgeSet.ncard * 2 ^ (outerEdges S).ncard) := by ring

/-- Strict monotonicity drop for any growing self-nesting (`n₁ < n₂`, `B₂.card ≤ B₁.card`). -/
theorem selfNesting_touchCount_lt (S : SelfNesting F₁ B₁ F₂ B₂)
    (hF₁ : TouchesBoundary F₁ B₁) (hn : n₁ < n₂) (hB : B₂.card ≤ B₁.card) :
    touchCount F₂ B₂ * 2 ^ F₁.edgeSet.ncard < touchCount F₁ B₁ * 2 ^ F₂.edgeSet.ncard := by
  have hgap := selfNesting_touchCount_gap S hF₁ hn hB
  have hpos : 0 < 2 ^ F₁.edgeSet.ncard := Nat.two_pow_pos _
  omega

end NestingProof

/-! ### Part 4: Universal `t`-terminal no-self-nesting & `t = 1` corollaries -/

/-- Universal `t`-terminal no-self-nesting theorem: NO two `t`-terminal reliability twins
`(F₁, b₁)` and `(F₂, b₂)` with `n₁ < n₂` and `TouchesBoundary F₁ (univ.image b₁)` can
self-nest, for any `t : ℕ`, any host graph, and any outer attachments. -/
theorem no_self_nesting_reliability_twin {n₁ n₂ t : ℕ}
    {F₁ : SimpleGraph (Fin n₁)} {b₁ : Fin t ↪ Fin n₁}
    {F₂ : SimpleGraph (Fin n₂)} {b₂ : Fin t ↪ Fin n₂}
    (S : SelfNesting F₁ (Finset.univ.image b₁) F₂ (Finset.univ.image b₂))
    (hF₁ : TouchesBoundary F₁ (Finset.univ.image b₁))
    (hn : n₁ < n₂) :
    ¬ IsReliabilityTwin F₁ b₁ F₂ b₂ := by
  intro htwin
  have heq := reliabilityTwin_touchCount_eq htwin
  have hB : (Finset.univ.image b₂).card ≤ (Finset.univ.image b₁).card := by
    rw [card_image_of_injective _ b₁.injective, card_image_of_injective _ b₂.injective]
  have hlt := selfNesting_touchCount_lt S hF₁ hn hB
  omega

/-- `t = 1` corollary: any strict cut-vertex extension `F₂` of a connected graph `F₁`
(`n₁ < n₂`) has strictly lower all-terminal reliability than `F₁`. -/
theorem selfNesting_singleton_rel_lt {n₁ n₂ : ℕ}
    {F₁ : SimpleGraph (Fin n₁)} {r₁ : Fin n₁}
    {F₂ : SimpleGraph (Fin n₂)} {r₂ : Fin n₂}
    (S : SelfNesting F₁ {r₁} F₂ {r₂})
    (hF₁ : F₁.Connected) (hn : n₁ < n₂) :
    connectingCount F₂ * 2 ^ F₁.edgeSet.ncard < connectingCount F₁ * 2 ^ F₂.edgeSet.ncard := by
  have htb : TouchesBoundary F₁ {r₁} := (touchesBoundary_singleton_iff F₁ r₁).mpr hF₁
  have hB : ({r₂} : Finset (Fin n₂)).card ≤ ({r₁} : Finset (Fin n₁)).card := by simp
  have hlt := selfNesting_touchCount_lt S htb hn hB
  rwa [touchCount_singleton_eq_connectingCount, touchCount_singleton_eq_connectingCount] at hlt

/-- `t = 1` half-connected corollary: if `F₁` is half-connected and `F₂` (`n₁ < n₂`)
strictly extends `F₁` across a single cut-vertex, then `F₂` has reliability strictly
below `1/2` and is not half-connected. -/
theorem no_self_nesting_half_cut_vertex {n₁ n₂ : ℕ}
    {F₁ : SimpleGraph (Fin n₁)} {r₁ : Fin n₁}
    {F₂ : SimpleGraph (Fin n₂)} {r₂ : Fin n₂}
    (S : SelfNesting F₁ {r₁} F₂ {r₂})
    (hhalf : IsHalfConnected F₁) (hn : n₁ < n₂) :
    2 * connectingCount F₂ < 2 ^ F₂.edgeSet.ncard ∧ ¬ IsHalfConnected F₂ := by
  have hF₁conn : F₁.Connected := by
    have hpos : 0 < connectingCount F₁ := by
      unfold IsHalfConnected at hhalf
      have : 0 < 2 ^ F₁.edgeSet.ncard := Nat.two_pow_pos _
      omega
    obtain ⟨H, hHle, hHconn⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hpos)
    have : Nonempty (Fin n₁) := ⟨r₁⟩
    exact ⟨fun u v => (hHconn u v).mono hHle⟩
  have hlt := selfNesting_singleton_rel_lt S hF₁conn hn
  unfold IsHalfConnected at hhalf
  have hmul : 2 * connectingCount F₂ * 2 ^ F₁.edgeSet.ncard <
      2 ^ F₂.edgeSet.ncard * 2 ^ F₁.edgeSet.ncard := by
    calc 2 * connectingCount F₂ * 2 ^ F₁.edgeSet.ncard
        = 2 * (connectingCount F₂ * 2 ^ F₁.edgeSet.ncard) := by ring
      _ < 2 * (connectingCount F₁ * 2 ^ F₂.edgeSet.ncard) := by omega
      _ = (2 * connectingCount F₁) * 2 ^ F₂.edgeSet.ncard := by ring
      _ = 2 ^ F₁.edgeSet.ncard * 2 ^ F₂.edgeSet.ncard := by rw [hhalf]
      _ = 2 ^ F₂.edgeSet.ncard * 2 ^ F₁.edgeSet.ncard := by ring
  have hstrict : 2 * connectingCount F₂ < 2 ^ F₂.edgeSet.ncard :=
    Nat.lt_of_mul_lt_mul_right hmul
  exact ⟨hstrict, fun h2 => by unfold IsHalfConnected at h2; omega⟩

end OMA.S_half_connected_spanning_subgraphs.NoSelfNesting

