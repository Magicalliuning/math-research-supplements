import OMAReductions.R_random_cluster_connectivity_positive_correlation_R4_H2_R1

-- Reduction random-cluster-connectivity-positive-correlation.R4.H2.R1.H2.R1
-- of step random-cluster-connectivity-positive-correlation.R4.H2.R1.H2
-- Credit: @Magicalliuning.
-- Parent entropy-variational reduction R4.H2.R1 (#352741) and derivative reduction R4 (#354515).

/-!
Eliminates all 0/1-vertex cuts separating `{a, b}` from `{c, d}`, eliminates all
unmarked dangling 1-vertex-separated blocks (including isolated vertices, unmarked leaves,
and unmarked connected components) via exact conditional transfer + Shannon entropy chain
rule, canonicalizes `(a, b, c, d)` to `(0, 1, 2, 3)` with full `D_4` terminal-degree
normalization, and splits the remaining connected core by presence/absence of a direct
terminal edge (`G.Adj 0 1 ∨ G.Adj 2 3` vs `¬ G.Adj 0 1 ∧ ¬ G.Adj 2 3`).

1. **Exact 0/1-vertex cut bijection**: if a vertex `w` lies on every `G`-walk between
   `{a, b}` and `{c, d}`, then `G.edgeFinset` partitions as `E₁ ⊔ E₂` across `V₁ ∩ V₂ = {w}`
   with `a, b ∈ V₁`, `c, d ∈ V₂`, and `CC A + n = CC (A ∩ E₁) + CC (A ∩ E₂)`. The swap
   involution `Φ (A, B) = ((A ∩ E₁) ∪ (B ∩ E₂), (B ∩ E₁) ∪ (A ∩ E₂))` maps `S ≃ T` while
   preserving `L w'`, `K`, `P`, `C`, and `F` identically.
2. **Exact conditional reduction of unmarked dangling blocks**: if an unmarked vertex `v₀`
   is separated from `{a, b, c, d}` by a single vertex `w ≠ v₀` (covering isolated vertices,
   unmarked leaves, disconnected unmarked components, and attached unmarked biconnected
   blocks), then `G.edgeFinset = E_in ⊔ E_out` across `V_in ∩ V_out = {w}` with `|V_in| < n`.
   Conditioning `p` on `σ = (A ∩ E_out, B ∩ E_out)`, applying strong induction on `|V_in|`,
   and lifting back preserves `L` identically while cancelling the block entropy `negMulLog α_σ`
   and the additive component-count shift `Δ_σ`, yielding `C T r ≤ C S p` and `F S p ≤ F T r`.
3. **Canonicalization & split**: vertex permutation + `D_4` terminal symmetry normalizes
   `(a, b, c, d)` to `(0, 1, 2, 3)` with `deg 0 ≤ deg 1`, `deg 2 ≤ deg 3`, `deg 0 ≤ deg 2`,
   splitting into `H1` (`G.Adj 0 1 ∨ G.Adj 2 3`) and `H2` (`¬ G.Adj 0 1 ∧ ¬ G.Adj 2 3`).
-/

namespace OMA.R_random_cluster_connectivity_positive_correlation_R4_H2_R1_H2_R1

open Finset Real
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE

/-- Canonical connected 2-separated cold variational transfer core with terminals `(0, 1, 2, 3)`,
no unmarked dangling 1-vertex block, `D_4`-normalized terminal degrees, and a direct terminal
edge `G.Adj 0 1 ∨ G.Adj 2 3`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (hn : 4 ≤ n) (G : SimpleGraph (Fin n)),
    let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    let c : Fin n := ⟨2, by omega⟩
    let d : Fin n := ⟨3, by omega⟩
    G.Connected →
    (∀ w : Fin n, ∃ (s t : Fin n) (γ : G.Walk s t),
      (s = a ∨ s = b) ∧ (t = c ∨ t = d) ∧ w ∉ γ.support) →
    (∀ v : Fin n, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
      ∀ w : Fin n, w ≠ v → ∃ t : Fin n,
        (t = a ∨ t = b ∨ t = c ∨ t = d) ∧ ∃ γ : G.Walk v t, w ∉ γ.support) →
    (∀ v : Fin n, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
      2 ≤ (G.edgeFinset.filter fun e => v ∈ e).card) →
    (G.edgeFinset.filter fun e => a ∈ e).card ≤ (G.edgeFinset.filter fun e => b ∈ e).card →
    (G.edgeFinset.filter fun e => c ∈ e).card ≤ (G.edgeFinset.filter fun e => d ∈ e).card →
    (G.edgeFinset.filter fun e => a ∈ e).card ≤ (G.edgeFinset.filter fun e => c ∈ e).card →
    (G.Adj a b ∨ G.Adj c d) →
    let E := Finset (Sym2 (Fin n))
    let X := connectivityEvent a b
    let Y := connectivityEvent c d
    let M := fun P : E → Prop => G.edgeFinset.powerset.filter P
    let S := M (fun A => X A ∧ ¬ Y A) ×ˢ M (fun A => Y A ∧ ¬ X A)
    let T := M (fun A => X A ∧ Y A) ×ˢ M (fun A => ¬ X A ∧ ¬ Y A)
    let K := fun i : E × E => (componentCount i.1 : ℝ) + componentCount i.2
    let L := fun (w : Sym2 (Fin n) → ℝ) (i : E × E) =>
      (∑ e ∈ i.1, w e) + ∑ e ∈ i.2, w e
    let P := fun (U : Finset (E × E)) (p : E × E → ℝ) => ∑ i ∈ U, negMulLog (p i)
    let C := fun (U : Finset (E × E)) (p : E × E → ℝ) => ∑ i ∈ U, p i * K i
    let F := fun U p => P U p - C U p
    ∀ p : E × E → ℝ, (∀ i ∈ S, 0 < p i) → (∑ i ∈ S, p i) = 1 →
      ∃ r : E × E → ℝ, (∀ i ∈ T, 0 ≤ r i) ∧ (∑ i ∈ T, r i) = 1 ∧
        (∀ w, ∑ i ∈ S, p i * L w i = ∑ i ∈ T, r i * L w i) ∧
        F S p ≤ F T r ∧ C T r ≤ C S p

/-- Canonical connected 2-separated cold variational transfer core with terminals `(0, 1, 2, 3)`,
no unmarked dangling 1-vertex block, `D_4`-normalized terminal degrees, and no direct terminal
edge (`¬ G.Adj 0 1 ∧ ¬ G.Adj 2 3`). -/
def H2 : Prop :=
  ∀ (n : ℕ) (hn : 4 ≤ n) (G : SimpleGraph (Fin n)),
    let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    let c : Fin n := ⟨2, by omega⟩
    let d : Fin n := ⟨3, by omega⟩
    G.Connected →
    (∀ w : Fin n, ∃ (s t : Fin n) (γ : G.Walk s t),
      (s = a ∨ s = b) ∧ (t = c ∨ t = d) ∧ w ∉ γ.support) →
    (∀ v : Fin n, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
      ∀ w : Fin n, w ≠ v → ∃ t : Fin n,
        (t = a ∨ t = b ∨ t = c ∨ t = d) ∧ ∃ γ : G.Walk v t, w ∉ γ.support) →
    (∀ v : Fin n, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
      2 ≤ (G.edgeFinset.filter fun e => v ∈ e).card) →
    (G.edgeFinset.filter fun e => a ∈ e).card ≤ (G.edgeFinset.filter fun e => b ∈ e).card →
    (G.edgeFinset.filter fun e => c ∈ e).card ≤ (G.edgeFinset.filter fun e => d ∈ e).card →
    (G.edgeFinset.filter fun e => a ∈ e).card ≤ (G.edgeFinset.filter fun e => c ∈ e).card →
    (¬ G.Adj a b ∧ ¬ G.Adj c d) →
    let E := Finset (Sym2 (Fin n))
    let X := connectivityEvent a b
    let Y := connectivityEvent c d
    let M := fun P : E → Prop => G.edgeFinset.powerset.filter P
    let S := M (fun A => X A ∧ ¬ Y A) ×ˢ M (fun A => Y A ∧ ¬ X A)
    let T := M (fun A => X A ∧ Y A) ×ˢ M (fun A => ¬ X A ∧ ¬ Y A)
    let K := fun i : E × E => (componentCount i.1 : ℝ) + componentCount i.2
    let L := fun (w : Sym2 (Fin n) → ℝ) (i : E × E) =>
      (∑ e ∈ i.1, w e) + ∑ e ∈ i.2, w e
    let P := fun (U : Finset (E × E)) (p : E × E → ℝ) => ∑ i ∈ U, negMulLog (p i)
    let C := fun (U : Finset (E × E)) (p : E × E → ℝ) => ∑ i ∈ U, p i * K i
    let F := fun U p => P U p - C U p
    ∀ p : E × E → ℝ, (∀ i ∈ S, 0 < p i) → (∑ i ∈ S, p i) = 1 →
      ∃ r : E × E → ℝ, (∀ i ∈ T, 0 ≤ r i) ∧ (∑ i ∈ T, r i) = 1 ∧
        (∀ w, ∑ i ∈ S, p i * L w i = ∑ i ∈ T, r i * L w i) ∧
        F S p ≤ F T r ∧ C T r ≤ C S p

section Helpers
noncomputable section

/-- Matches `let M := fun P : E → Prop => G.edgeFinset.powerset.filter P` definitionally
with the exact same `Classical.propDecidable` instance. -/
private def MF {n : ℕ} (G : SimpleGraph (Fin n)) (P : Finset (Sym2 (Fin n)) → Prop) :
    Finset (Finset (Sym2 (Fin n))) :=
  G.edgeFinset.powerset.filter P

private lemma mem_MF {n : ℕ} {G : SimpleGraph (Fin n)} {P : Finset (Sym2 (Fin n)) → Prop}
    {A : Finset (Sym2 (Fin n))} :
    A ∈ MF G P ↔ A ⊆ G.edgeFinset ∧ P A := by
  simp [MF, mem_filter, mem_powerset]

private lemma MF_congr {n : ℕ} {G : SimpleGraph (Fin n)} {P Q : Finset (Sym2 (Fin n)) → Prop}
    (h : ∀ A, P A ↔ Q A) : MF G P = MF G Q := by
  ext A; simp only [mem_MF, h]

private def ColdProp {n : ℕ} (G : SimpleGraph (Fin n)) (a b c d : Fin n) : Prop :=
  let E := Finset (Sym2 (Fin n))
  let S := MF G (fun A => CE a b A ∧ ¬ CE c d A) ×ˢ MF G (fun A => CE c d A ∧ ¬ CE a b A)
  let T := MF G (fun A => CE a b A ∧ CE c d A) ×ˢ MF G (fun A => ¬ CE a b A ∧ ¬ CE c d A)
  let K := fun i : E × E => (CC i.1 : ℝ) + CC i.2
  let L := fun (w : Sym2 (Fin n) → ℝ) (i : E × E) => (∑ e ∈ i.1, w e) + ∑ e ∈ i.2, w e
  let P := fun (U : Finset (E × E)) (p : E × E → ℝ) => ∑ i ∈ U, negMulLog (p i)
  let C := fun (U : Finset (E × E)) (p : E × E → ℝ) => ∑ i ∈ U, p i * K i
  let F := fun U p => P U p - C U p
  ∀ p : E × E → ℝ, (∀ i ∈ S, 0 < p i) → (∑ i ∈ S, p i) = 1 →
    ∃ r : E × E → ℝ, (∀ i ∈ T, 0 ≤ r i) ∧ (∑ i ∈ T, r i) = 1 ∧
      (∀ w, ∑ i ∈ S, p i * L w i = ∑ i ∈ T, r i * L w i) ∧
      F S p ≤ F T r ∧ C T r ≤ C S p

private lemma walk_const {V W : Type*} {A : Finset (Sym2 V)} (f : V → W)
    (hf : ∀ u v, s(u, v) ∈ A → f u = f v) {x y : V} (hc : CE x y A) : f x = f y := by
  obtain ⟨γ⟩ := hc
  induction γ with
  | nil => rfl
  | cons h _ ih => exact (hf _ _ h.1).trans ih

private lemma mem_conn {V : Type*} {A : Finset (Sym2 V)} {u v : V} (h : s(u, v) ∈ A) :
    CE u v A := by
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.rfl
  · exact SimpleGraph.Adj.reachable ⟨h, huv⟩

private lemma inc_conn {V : Type*} {A B : Finset (Sym2 V)} (h : A ⊆ B) {u v : V}
    (hc : CE u v A) : CE u v B := by
  let f : V → (spanningGraph B).ConnectedComponent := (spanningGraph B).connectedComponentMk
  exact SimpleGraph.ConnectedComponent.eq.mp
    (walk_const f (fun x y hxy => SimpleGraph.ConnectedComponent.sound (mem_conn (h hxy))) hc)

private lemma ce_symm_iff {V : Type*} {A : Finset (Sym2 V)} {u v : V} :
    CE u v A ↔ CE v u A := ⟨fun h => h.symm, fun h => h.symm⟩

private lemma ce_implies_graph_reach {n : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Sym2 (Fin n))}
    (hA : A ⊆ G.edgeFinset) {u v : Fin n} (hc : CE u v A) : G.Reachable u v := by
  let f : Fin n → G.ConnectedComponent := G.connectedComponentMk
  exact SimpleGraph.ConnectedComponent.eq.mp (walk_const f (fun x y hxy =>
    SimpleGraph.ConnectedComponent.sound
      (SimpleGraph.Adj.reachable (SimpleGraph.mem_edgeFinset.mp (hA hxy)))) hc)

/-- Exact connectivity & component-count decomposition across a 1-vertex cut `V₁ ∩ V₂ = {w}`. -/
private lemma cut_conn_left {n : ℕ} (V₁ V₂ : Fin n → Prop) (w : Fin n)
    (_hw1 : V₁ w) (_hw2 : V₂ w) (hinter : ∀ x, V₁ x ∧ V₂ x → x = w)
    {E₁ E₂ A : Finset (Sym2 (Fin n))}
    (hA : A ⊆ E₁ ∪ E₂)
    (hE₁ : ∀ u v, s(u, v) ∈ E₁ → V₁ u ∧ V₁ v)
    (hE₂ : ∀ u v, s(u, v) ∈ E₂ → V₂ u ∧ V₂ v)
    {x y : Fin n} (hx : V₁ x) (hy : V₁ y) :
    CE x y A ↔ CE x y (A ∩ E₁) := by
  constructor
  · intro hc
    let proj : Fin n → Fin n := fun z => if V₁ z then z else w
    let f : Fin n → (spanningGraph (A ∩ E₁)).ConnectedComponent :=
      fun z => (spanningGraph (A ∩ E₁)).connectedComponentMk (proj z)
    have hf : ∀ u v, s(u, v) ∈ A → f u = f v := by
      intro u v huv
      rcases mem_union.mp (hA huv) with h1 | h2
      · obtain ⟨hu1, hv1⟩ := hE₁ u v h1
        simp only [f, proj, if_pos hu1, if_pos hv1]
        exact SimpleGraph.ConnectedComponent.sound (mem_conn (mem_inter.mpr ⟨huv, h1⟩))
      · obtain ⟨hu2, hv2⟩ := hE₂ u v h2
        have hpu : proj u = w := by
          dsimp [proj]; split_ifs with h
          · exact hinter u ⟨h, hu2⟩
          · rfl
        have hpv : proj v = w := by
          dsimp [proj]; split_ifs with h
          · exact hinter v ⟨h, hv2⟩
          · rfl
        simp only [f, hpu, hpv]
    have hEq := walk_const f hf hc
    simp only [f, proj, if_pos hx, if_pos hy] at hEq
    exact SimpleGraph.ConnectedComponent.eq.mp hEq
  · exact inc_conn inter_subset_left

private lemma cut_cross_hits_w {n : ℕ} (V₁ V₂ : Fin n → Prop) (w : Fin n)
    (hinter : ∀ x, V₁ x ∧ V₂ x → x = w)
    {E₁ E₂ A : Finset (Sym2 (Fin n))}
    (hA : A ⊆ E₁ ∪ E₂)
    (hE₁ : ∀ u v, s(u, v) ∈ E₁ → V₁ u ∧ V₁ v)
    (hE₂ : ∀ u v, s(u, v) ∈ E₂ → V₂ u ∧ V₂ v)
    {x y : Fin n} (hc : CE x y A) (hx : V₁ x) (hy : V₂ y) :
    CE x w A := by
  obtain ⟨γ⟩ := hc
  induction γ with
  | nil => rw [hinter _ ⟨hx, hy⟩]; exact SimpleGraph.Reachable.rfl
  | @cons u v z huv _ ih =>
    by_cases hv : V₁ v
    · exact (SimpleGraph.Adj.reachable huv).trans (ih hv hy)
    · rcases mem_union.mp (hA huv.1) with h1 | h2
      · exact False.elim (hv (hE₁ u v h1).2)
      · rw [hinter u ⟨hx, (hE₂ u v h2).1⟩]; exact SimpleGraph.Reachable.rfl

private lemma cut_componentCount {n : ℕ} (V₁ V₂ : Fin n → Prop) (w : Fin n)
    (hw1 : V₁ w) (hw2 : V₂ w) (hcov : ∀ x, V₁ x ∨ V₂ x) (hinter : ∀ x, V₁ x ∧ V₂ x → x = w)
    {E₁ E₂ A : Finset (Sym2 (Fin n))}
    (hA : A ⊆ E₁ ∪ E₂)
    (hE₁ : ∀ u v, s(u, v) ∈ E₁ → V₁ u ∧ V₁ v)
    (hE₂ : ∀ u v, s(u, v) ∈ E₂ → V₂ u ∧ V₂ v) :
    CC A + n = CC (A ∩ E₁) + CC (A ∩ E₂) := by
  let A₁ := A ∩ E₁
  let A₂ := A ∩ E₂
  have hL : ∀ {x y}, V₁ x → V₁ y → (CE x y A ↔ CE x y A₁) :=
    fun hx hy => cut_conn_left V₁ V₂ w hw1 hw2 hinter hA hE₁ hE₂ hx hy
  have hR : ∀ {x y}, V₂ x → V₂ y → (CE x y A ↔ CE x y A₂) :=
    fun hx hy => cut_conn_left V₂ V₁ w hw2 hw1 (fun z ⟨h2, h1⟩ => hinter z ⟨h1, h2⟩)
      (by rwa [union_comm]) hE₂ hE₁ hx hy
  let G0 := spanningGraph A
  let G1 := spanningGraph A₁
  let G2 := spanningGraph A₂
  let C0 : Finset G0.ConnectedComponent := univ
  let C1 : Finset G1.ConnectedComponent := univ
  let C2 : Finset G2.ConnectedComponent := univ
  have hcc0 : CC A = C0.card := by simp [CC, C0, Nat.card_eq_fintype_card, G0]
  have hcc1 : CC A₁ = C1.card := by simp [CC, C1, Nat.card_eq_fintype_card, G1]
  have hcc2 : CC A₂ = C2.card := by simp [CC, C2, Nat.card_eq_fintype_card, G2]
  let cw0 := G0.connectedComponentMk w
  let cw1 := G1.connectedComponentMk w
  let cw2 := G2.connectedComponentMk w
  let D1 := (univ.filter fun x : Fin n => V₁ x ∧ ¬ CE x w A).image G0.connectedComponentMk
  let D2 := (univ.filter fun x : Fin n => V₂ x ∧ ¬ CE x w A).image G0.connectedComponentMk
  let D1' := (univ.filter fun x : Fin n => V₁ x ∧ ¬ CE x w A₁).image G1.connectedComponentMk
  let D2' := (univ.filter fun x : Fin n => V₂ x ∧ ¬ CE x w A₂).image G2.connectedComponentMk
  let S1 := (univ.filter fun x : Fin n => ¬ V₁ x).image G1.connectedComponentMk
  let S2 := (univ.filter fun x : Fin n => ¬ V₂ x).image G2.connectedComponentMk
  -- 1. C0 = {cw0} ∪ D1 ∪ D2 (disjoint)
  have hC0_eq : C0 = insert cw0 (D1 ∪ D2) := by
    ext c; simp only [C0, mem_univ, mem_insert, mem_union, D1, D2, mem_image, mem_filter, true_and, true_iff]
    obtain ⟨x, rfl⟩ := Quot.exists_rep c
    by_cases hxw : CE x w A
    · left; exact SimpleGraph.ConnectedComponent.sound hxw
    · right
      rcases hcov x with h1 | h2
      · exact Or.inl ⟨x, ⟨h1, hxw⟩, rfl⟩
      · exact Or.inr ⟨x, ⟨h2, hxw⟩, rfl⟩
  have hcw0_not : cw0 ∉ D1 ∪ D2 := by
    intro h
    rcases mem_union.mp h with h1 | h2
    · obtain ⟨x, hx, heq⟩ := mem_image.mp h1
      exact (mem_filter.mp hx).2.2 (SimpleGraph.ConnectedComponent.eq.mp heq)
    · obtain ⟨x, hx, heq⟩ := mem_image.mp h2
      exact (mem_filter.mp hx).2.2 (SimpleGraph.ConnectedComponent.eq.mp heq)
  have hD12_disj : Disjoint D1 D2 := by
    rw [disjoint_left]
    intro c hc1 hc2
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hc1
    obtain ⟨y, hy, hyEq⟩ := mem_image.mp hc2
    obtain ⟨hx1, hxnw⟩ := (mem_filter.mp hx).2
    obtain ⟨hy2, _⟩ := (mem_filter.mp hy).2
    have hxy : CE x y A := SimpleGraph.ConnectedComponent.eq.mp hyEq.symm
    exact hxnw (cut_cross_hits_w V₁ V₂ w hinter hA hE₁ hE₂ hxy hx1 hy2)
  have hC0_card : C0.card = 1 + D1.card + D2.card := by
    rw [hC0_eq, card_insert_of_notMem hcw0_not, card_union_of_disjoint hD12_disj]; omega
  -- 2. C1 = {cw1} ∪ D1' ∪ S1 (disjoint)
  have hiso1 : ∀ x y : Fin n, ¬ V₁ x → CE x y A₁ → x = y := by
    intro x y hnx hc
    obtain ⟨γ⟩ := hc
    cases γ with
    | nil => rfl
    | cons h _ => exact False.elim (hnx (hE₁ _ _ (mem_inter.mp h.1).2).1)
  have hC1_eq : C1 = insert cw1 (D1' ∪ S1) := by
    ext c; simp only [C1, mem_univ, mem_insert, mem_union, D1', S1, mem_image, mem_filter, true_and, true_iff]
    obtain ⟨x, rfl⟩ := Quot.exists_rep c
    by_cases hx1 : V₁ x
    · by_cases hxw : CE x w A₁
      · left; exact SimpleGraph.ConnectedComponent.sound hxw
      · right; exact Or.inl ⟨x, ⟨hx1, hxw⟩, rfl⟩
    · right; exact Or.inr ⟨x, hx1, rfl⟩
  have hcw1_not : cw1 ∉ D1' ∪ S1 := by
    intro h
    rcases mem_union.mp h with h1 | h2
    · obtain ⟨x, hx, heq⟩ := mem_image.mp h1
      exact (mem_filter.mp hx).2.2 (SimpleGraph.ConnectedComponent.eq.mp heq)
    · obtain ⟨x, hx, heq⟩ := mem_image.mp h2
      have hnx := (mem_filter.mp hx).2
      have : x = w := hiso1 x w hnx (SimpleGraph.ConnectedComponent.eq.mp heq)
      exact hnx (this ▸ hw1)
  have hD1S1_disj : Disjoint D1' S1 := by
    rw [disjoint_left]
    intro c hc1 hc2
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hc1
    obtain ⟨y, hy, hyEq⟩ := mem_image.mp hc2
    have hxy : CE y x A₁ := SimpleGraph.ConnectedComponent.eq.mp hyEq
    have := hiso1 y x (mem_filter.mp hy).2 hxy
    exact (mem_filter.mp hy).2 (this ▸ (mem_filter.mp hx).2.1)
  have hS1_card : S1.card = (univ.filter fun x : Fin n => ¬ V₁ x).card := by
    refine card_image_of_injOn fun x hx y hy hxy => hiso1 x y (mem_filter.mp hx).2
      (SimpleGraph.ConnectedComponent.eq.mp hxy)
  have hC1_card : C1.card = 1 + D1'.card + (univ.filter fun x : Fin n => ¬ V₁ x).card := by
    rw [hC1_eq, card_insert_of_notMem hcw1_not, card_union_of_disjoint hD1S1_disj, hS1_card]; omega
  -- 3. C2 = {cw2} ∪ D2' ∪ S2 (disjoint)
  have hiso2 : ∀ x y : Fin n, ¬ V₂ x → CE x y A₂ → x = y := by
    intro x y hnx hc
    obtain ⟨γ⟩ := hc
    cases γ with
    | nil => rfl
    | cons h _ => exact False.elim (hnx (hE₂ _ _ (mem_inter.mp h.1).2).1)
  have hC2_eq : C2 = insert cw2 (D2' ∪ S2) := by
    ext c; simp only [C2, mem_univ, mem_insert, mem_union, D2', S2, mem_image, mem_filter, true_and, true_iff]
    obtain ⟨x, rfl⟩ := Quot.exists_rep c
    by_cases hx2 : V₂ x
    · by_cases hxw : CE x w A₂
      · left; exact SimpleGraph.ConnectedComponent.sound hxw
      · right; exact Or.inl ⟨x, ⟨hx2, hxw⟩, rfl⟩
    · right; exact Or.inr ⟨x, hx2, rfl⟩
  have hcw2_not : cw2 ∉ D2' ∪ S2 := by
    intro h
    rcases mem_union.mp h with h1 | h2
    · obtain ⟨x, hx, heq⟩ := mem_image.mp h1
      exact (mem_filter.mp hx).2.2 (SimpleGraph.ConnectedComponent.eq.mp heq)
    · obtain ⟨x, hx, heq⟩ := mem_image.mp h2
      have hnx := (mem_filter.mp hx).2
      have : x = w := hiso2 x w hnx (SimpleGraph.ConnectedComponent.eq.mp heq)
      exact hnx (this ▸ hw2)
  have hD2S2_disj : Disjoint D2' S2 := by
    rw [disjoint_left]
    intro c hc1 hc2
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hc1
    obtain ⟨y, hy, hyEq⟩ := mem_image.mp hc2
    have hxy : CE y x A₂ := SimpleGraph.ConnectedComponent.eq.mp hyEq
    have := hiso2 y x (mem_filter.mp hy).2 hxy
    exact (mem_filter.mp hy).2 (this ▸ (mem_filter.mp hx).2.1)
  have hS2_card : S2.card = (univ.filter fun x : Fin n => ¬ V₂ x).card := by
    refine card_image_of_injOn fun x hx y hy hxy => hiso2 x y (mem_filter.mp hx).2
      (SimpleGraph.ConnectedComponent.eq.mp hxy)
  have hC2_card : C2.card = 1 + D2'.card + (univ.filter fun x : Fin n => ¬ V₂ x).card := by
    rw [hC2_eq, card_insert_of_notMem hcw2_not, card_union_of_disjoint hD2S2_disj, hS2_card]; omega
  -- 4. D1.card = D1'.card and D2.card = D2'.card
  have hD1_eq : D1.card = D1'.card := by
    refine card_bij (fun c hc => G1.connectedComponentMk (Classical.choose (mem_image.mp hc)))
      ?_ ?_ ?_
    · intro c hc
      have hspec := Classical.choose_spec (mem_image.mp hc)
      obtain ⟨hx1, hnw⟩ := (mem_filter.mp hspec.1).2
      exact mem_image.mpr ⟨_, mem_filter.mpr ⟨mem_univ _, hx1, mt (hL hx1 hw1).mpr hnw⟩, rfl⟩
    · intro c₁ hc₁ c₂ hc₂ heq
      have h1 := Classical.choose_spec (mem_image.mp hc₁)
      have h2 := Classical.choose_spec (mem_image.mp hc₂)
      have hce1 : CE _ _ A₁ := SimpleGraph.ConnectedComponent.eq.mp heq
      have hce0 : CE _ _ A := (hL (mem_filter.mp h1.1).2.1 (mem_filter.mp h2.1).2.1).mpr hce1
      rw [← h1.2, ← h2.2]; exact SimpleGraph.ConnectedComponent.sound hce0
    · intro c' hc'
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hc'
      obtain ⟨hx1, hnw⟩ := (mem_filter.mp hx).2
      have hmem : G0.connectedComponentMk x ∈ D1 :=
        mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx1, mt (hL hx1 hw1).mp hnw⟩, rfl⟩
      refine ⟨G0.connectedComponentMk x, hmem, ?_⟩
      have hspec := Classical.choose_spec (mem_image.mp hmem)
      have hce0 : CE _ x A := SimpleGraph.ConnectedComponent.eq.mp hspec.2
      exact SimpleGraph.ConnectedComponent.sound ((hL (mem_filter.mp hspec.1).2.1 hx1).mp hce0)
  have hD2_eq : D2.card = D2'.card := by
    refine card_bij (fun c hc => G2.connectedComponentMk (Classical.choose (mem_image.mp hc)))
      ?_ ?_ ?_
    · intro c hc
      have hspec := Classical.choose_spec (mem_image.mp hc)
      obtain ⟨hx2, hnw⟩ := (mem_filter.mp hspec.1).2
      exact mem_image.mpr ⟨_, mem_filter.mpr ⟨mem_univ _, hx2, mt (hR hx2 hw2).mpr hnw⟩, rfl⟩
    · intro c₁ hc₁ c₂ hc₂ heq
      have h1 := Classical.choose_spec (mem_image.mp hc₁)
      have h2 := Classical.choose_spec (mem_image.mp hc₂)
      have hce2 : CE _ _ A₂ := SimpleGraph.ConnectedComponent.eq.mp heq
      have hce0 : CE _ _ A := (hR (mem_filter.mp h1.1).2.1 (mem_filter.mp h2.1).2.1).mpr hce2
      rw [← h1.2, ← h2.2]; exact SimpleGraph.ConnectedComponent.sound hce0
    · intro c' hc'
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hc'
      obtain ⟨hx2, hnw⟩ := (mem_filter.mp hx).2
      have hmem : G0.connectedComponentMk x ∈ D2 :=
        mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx2, mt (hR hx2 hw2).mp hnw⟩, rfl⟩
      refine ⟨G0.connectedComponentMk x, hmem, ?_⟩
      have hspec := Classical.choose_spec (mem_image.mp hmem)
      have hce0 : CE _ x A := SimpleGraph.ConnectedComponent.eq.mp hspec.2
      exact SimpleGraph.ConnectedComponent.sound ((hR (mem_filter.mp hspec.1).2.1 hx2).mp hce0)
  -- 5. Count non-V₁ and non-V₂ vertices: they partition univ \ {w}!
  have hV_sum : (univ.filter fun x : Fin n => ¬ V₁ x).card +
      (univ.filter fun x : Fin n => ¬ V₂ x).card + 1 = n := by
    have hdisj : Disjoint (univ.filter fun x : Fin n => ¬ V₁ x) (univ.filter fun x : Fin n => ¬ V₂ x) := by
      rw [disjoint_left]
      intro x hx1 hx2
      rcases hcov x with h1 | h2
      · exact (mem_filter.mp hx1).2 h1
      · exact (mem_filter.mp hx2).2 h2
    have hunion : insert w ((univ.filter fun x : Fin n => ¬ V₁ x) ∪
        (univ.filter fun x : Fin n => ¬ V₂ x)) = (univ : Finset (Fin n)) := by
      ext x
      simp only [mem_insert, mem_union, mem_filter, mem_univ, true_and, iff_true]
      by_cases hxw : x = w
      · exact Or.inl hxw
      · right
        by_cases h1 : V₁ x
        · exact Or.inr fun h2 => hxw (hinter x ⟨h1, h2⟩)
        · exact Or.inl h1
    have hw_not : w ∉ (univ.filter fun x : Fin n => ¬ V₁ x) ∪ (univ.filter fun x : Fin n => ¬ V₂ x) := by
      simp [hw1, hw2]
    have hcard := congrArg Finset.card hunion
    rw [card_insert_of_notMem hw_not, card_union_of_disjoint hdisj, card_univ, Fintype.card_fin] at hcard
    omega
  rw [hcc0, hcc1, hcc2, hC0_card, hC1_card, hC2_card, hD1_eq, hD2_eq]
  omega

/-- Exact swap transfer when a vertex `w` lies on every `G`-walk between `{a, b}` and `{c, d}`. -/
private lemma transfer_of_cut {n : ℕ} (G : SimpleGraph (Fin n)) (a b c d w : Fin n)
    (hcut : ∀ (s t : Fin n) (γ : G.Walk s t), (s = a ∨ s = b) → (t = c ∨ t = d) → w ∈ γ.support) :
    ColdProp G a b c d := by
  intro p hp hp1
  let E := Finset (Sym2 (Fin n))
  let S := MF G (fun A => CE a b A ∧ ¬ CE c d A) ×ˢ MF G (fun A => CE c d A ∧ ¬ CE a b A)
  let T := MF G (fun A => CE a b A ∧ CE c d A) ×ˢ MF G (fun A => ¬ CE a b A ∧ ¬ CE c d A)
  let V₁ : Fin n → Prop := fun x =>
    x = w ∨ ∃ s : Fin n, (s = a ∨ s = b) ∧ s ≠ w ∧ ∃ γ : G.Walk s x, w ∉ γ.support
  let V₂ : Fin n → Prop := fun x => x = w ∨ ¬ V₁ x
  have hw1 : V₁ w := Or.inl rfl
  have hw2 : V₂ w := Or.inl rfl
  have hcov : ∀ x, V₁ x ∨ V₂ x := fun x => by by_cases h : V₁ x; exact Or.inl h; exact Or.inr (Or.inr h)
  have hinter : ∀ x, V₁ x ∧ V₂ x → x = w := fun x ⟨h1, h2⟩ => h2.resolve_right (not_not.mpr h1)
  have ha1 : V₁ a := by
    by_cases h : a = w; exact Or.inl h
    exact Or.inr ⟨a, Or.inl rfl, h, SimpleGraph.Walk.nil, by simp [Ne.symm h]⟩
  have hb1 : V₁ b := by
    by_cases h : b = w; exact Or.inl h
    exact Or.inr ⟨b, Or.inr rfl, h, SimpleGraph.Walk.nil, by simp [Ne.symm h]⟩
  have hc2 : V₂ c := by
    by_cases h : c = w; exact Or.inl h
    refine Or.inr fun hc1 => ?_
    rcases hc1 with hcw | ⟨s, hs, _, γ, hnw⟩
    · exact h hcw
    · exact hnw (hcut s c γ hs (Or.inl rfl))
  have hd2 : V₂ d := by
    by_cases h : d = w; exact Or.inl h
    refine Or.inr fun hd1 => ?_
    rcases hd1 with hdw | ⟨s, hs, _, γ, hnw⟩
    · exact h hdw
    · exact hnw (hcut s d γ hs (Or.inr rfl))
  have hno_cross : ∀ u v, G.Adj u v → V₁ u → u ≠ w → V₁ v := by
    intro u v huv hu1 huw
    rcases hu1 with rfl | ⟨s, hs, hsw, γ, hnw⟩
    · exact False.elim (huw rfl)
    · by_cases hvw : v = w
      · exact Or.inl hvw
      · refine Or.inr ⟨s, hs, hsw, γ.concat huv, ?_⟩
        rw [SimpleGraph.Walk.support_concat]
        simp [hnw, Ne.symm hvw]
  let E₁ : E := G.edgeFinset.filter fun e => ∀ x ∈ e, V₁ x
  let E₂ : E := G.edgeFinset \ E₁
  have hEdisj : Disjoint E₁ E₂ := disjoint_sdiff
  have hEunion : E₁ ∪ E₂ = G.edgeFinset := union_sdiff_of_subset (filter_subset _ _)
  have hE₁ : ∀ u v, s(u, v) ∈ E₁ → V₁ u ∧ V₁ v := fun u v h =>
    ⟨(mem_filter.mp h).2 u (Sym2.mem_mk_left u v), (mem_filter.mp h).2 v (Sym2.mem_mk_right u v)⟩
  have hE₂ : ∀ u v, s(u, v) ∈ E₂ → V₂ u ∧ V₂ v := by
    intro u v h
    obtain ⟨hG, hnot⟩ := mem_sdiff.mp h
    have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp hG
    have hnotall : ¬ (V₁ u ∧ V₁ v) := fun ⟨hu1, hv1⟩ => hnot (mem_filter.mpr ⟨hG, fun x hx => by
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption⟩)
    by_cases hu : V₁ u
    · have hv : ¬ V₁ v := fun hv => hnotall ⟨hu, hv⟩
      have huw : u = w := by by_contra hne; exact hv (hno_cross u v hadj hu hne)
      exact ⟨huw ▸ hw2, Or.inr hv⟩
    · by_cases hv : V₁ v
      · have hvw : v = w := by by_contra hne; exact hu (hno_cross v u hadj.symm hv hne)
        exact ⟨Or.inr hu, hvw ▸ hw2⟩
      · exact ⟨Or.inr hu, Or.inr hv⟩
  let Φ : E × E → E × E := fun i => ((i.1 ∩ E₁) ∪ (i.2 ∩ E₂), (i.2 ∩ E₁) ∪ (i.1 ∩ E₂))
  have hsplit : ∀ A ⊆ G.edgeFinset, (A ∩ E₁) ∪ (A ∩ E₂) = A := by
    intro A hA; rw [← inter_union_distrib_left, hEunion, inter_eq_left.mpr hA]
  have hΦ_inter : ∀ i : E × E,
      (Φ i).1 ∩ E₁ = i.1 ∩ E₁ ∧ (Φ i).1 ∩ E₂ = i.2 ∩ E₂ ∧
      (Φ i).2 ∩ E₁ = i.2 ∩ E₁ ∧ (Φ i).2 ∩ E₂ = i.1 ∩ E₂ := by
    intro i
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [union_inter_distrib_right, inter_assoc, inter_self, inter_assoc,
        disjoint_iff_inter_eq_empty.mp hEdisj.symm, inter_empty, union_empty]
    · rw [union_inter_distrib_right, inter_assoc, disjoint_iff_inter_eq_empty.mp hEdisj,
        inter_empty, empty_union, inter_assoc, inter_self]
    · rw [union_inter_distrib_right, inter_assoc, inter_self, inter_assoc,
        disjoint_iff_inter_eq_empty.mp hEdisj.symm, inter_empty, union_empty]
    · rw [union_inter_distrib_right, inter_assoc, disjoint_iff_inter_eq_empty.mp hEdisj,
        inter_empty, empty_union, inter_assoc, inter_self]
  have hΦ_inv : ∀ i : E × E, i.1 ⊆ G.edgeFinset → i.2 ⊆ G.edgeFinset → Φ (Φ i) = i := by
    intro i h1 h2
    obtain ⟨a1, a2, b1, b2⟩ := hΦ_inter i
    ext1
    · change ((Φ i).1 ∩ E₁) ∪ ((Φ i).2 ∩ E₂) = i.1
      rw [a1, b2, hsplit i.1 h1]
    · change ((Φ i).2 ∩ E₁) ∪ ((Φ i).1 ∩ E₂) = i.2
      rw [b1, a2, hsplit i.2 h2]
  have hΦ_sub : ∀ i : E × E, i.1 ⊆ G.edgeFinset → i.2 ⊆ G.edgeFinset →
      (Φ i).1 ⊆ G.edgeFinset ∧ (Φ i).2 ⊆ G.edgeFinset := fun i h1 h2 =>
    ⟨union_subset (inter_subset_left.trans h1) (inter_subset_left.trans h2),
     union_subset (inter_subset_left.trans h2) (inter_subset_left.trans h1)⟩
  have hX_cut : ∀ A ⊆ G.edgeFinset, CE a b A ↔ CE a b (A ∩ E₁) := fun A hA =>
    cut_conn_left V₁ V₂ w hw1 hw2 hinter (hEunion.symm ▸ hA) hE₁ hE₂ ha1 hb1
  have hY_cut : ∀ A ⊆ G.edgeFinset, CE c d A ↔ CE c d (A ∩ E₂) := fun A hA =>
    cut_conn_left V₂ V₁ w hw2 hw1 (fun z ⟨h2, h1⟩ => hinter z ⟨h1, h2⟩)
      (by rw [union_comm, hEunion]; exact hA) hE₂ hE₁ hc2 hd2
  have hΦ_ST : ∀ i ∈ S, Φ i ∈ T := by
    intro i hi
    obtain ⟨h1, h2⟩ := mem_product.mp hi
    obtain ⟨h1sub, h1X, h1nY⟩ := mem_MF.mp h1
    obtain ⟨h2sub, h2Y, h2nX⟩ := mem_MF.mp h2
    obtain ⟨hf1, hf2⟩ := hΦ_sub i h1sub h2sub
    obtain ⟨a1, a2, b1, b2⟩ := hΦ_inter i
    refine mem_product.mpr ⟨mem_MF.mpr ⟨hf1, ?_, ?_⟩, mem_MF.mpr ⟨hf2, ?_, ?_⟩⟩
    · rw [hX_cut _ hf1, a1]; exact (hX_cut _ h1sub).mp h1X
    · rw [hY_cut _ hf1, a2]; exact (hY_cut _ h2sub).mp h2Y
    · rw [hX_cut _ hf2, b1]; exact mt (hX_cut _ h2sub).mpr h2nX
    · rw [hY_cut _ hf2, b2]; exact mt (hY_cut _ h1sub).mpr h1nY
  have hΦ_TS : ∀ j ∈ T, Φ j ∈ S := by
    intro j hj
    obtain ⟨h1, h2⟩ := mem_product.mp hj
    obtain ⟨h1sub, h1X, h1Y⟩ := mem_MF.mp h1
    obtain ⟨h2sub, h2nX, h2nY⟩ := mem_MF.mp h2
    obtain ⟨hf1, hf2⟩ := hΦ_sub j h1sub h2sub
    obtain ⟨a1, a2, b1, b2⟩ := hΦ_inter j
    refine mem_product.mpr ⟨mem_MF.mpr ⟨hf1, ?_, ?_⟩, mem_MF.mpr ⟨hf2, ?_, ?_⟩⟩
    · rw [hX_cut _ hf1, a1]; exact (hX_cut _ h1sub).mp h1X
    · rw [hY_cut _ hf1, a2]; exact mt (hY_cut _ h2sub).mpr h2nY
    · rw [hY_cut _ hf2, b2]; exact (hY_cut _ h1sub).mp h1Y
    · rw [hX_cut _ hf2, b1]; exact mt (hX_cut _ h2sub).mpr h2nX
  have hΦ_K : ∀ i ∈ S, ((CC (Φ i).1 : ℝ) + CC (Φ i).2) = (CC i.1 : ℝ) + CC i.2 := by
    intro i hi
    obtain ⟨h1, h2⟩ := mem_product.mp hi
    have h1sub := (mem_MF.mp h1).1
    have h2sub := (mem_MF.mp h2).1
    obtain ⟨hf1, hf2⟩ := hΦ_sub i h1sub h2sub
    obtain ⟨a1, a2, b1, b2⟩ := hΦ_inter i
    have hc1 := cut_componentCount V₁ V₂ w hw1 hw2 hcov hinter (hEunion.symm ▸ h1sub) hE₁ hE₂
    have hc2 := cut_componentCount V₁ V₂ w hw1 hw2 hcov hinter (hEunion.symm ▸ h2sub) hE₁ hE₂
    have hcf1 := cut_componentCount V₁ V₂ w hw1 hw2 hcov hinter (hEunion.symm ▸ hf1) hE₁ hE₂
    have hcf2 := cut_componentCount V₁ V₂ w hw1 hw2 hcov hinter (hEunion.symm ▸ hf2) hE₁ hE₂
    rw [a1, a2] at hcf1
    rw [b1, b2] at hcf2
    have hnat : CC (Φ i).1 + CC (Φ i).2 = CC i.1 + CC i.2 := by omega
    exact_mod_cast hnat
  have hΦ_L : ∀ (w' : Sym2 (Fin n) → ℝ) (i : E × E), i ∈ S →
      ((∑ e ∈ (Φ i).1, w' e) + ∑ e ∈ (Φ i).2, w' e) = (∑ e ∈ i.1, w' e) + ∑ e ∈ i.2, w' e := by
    intro w' i hi
    obtain ⟨h1, h2⟩ := mem_product.mp hi
    have h1sub := (mem_MF.mp h1).1
    have h2sub := (mem_MF.mp h2).1
    have hd1 : Disjoint (i.1 ∩ E₁) (i.2 ∩ E₂) :=
      Disjoint.mono inter_subset_right inter_subset_right hEdisj
    have hd2 : Disjoint (i.2 ∩ E₁) (i.1 ∩ E₂) :=
      Disjoint.mono inter_subset_right inter_subset_right hEdisj
    have hd3 : Disjoint (i.1 ∩ E₁) (i.1 ∩ E₂) :=
      Disjoint.mono inter_subset_right inter_subset_right hEdisj
    have hd4 : Disjoint (i.2 ∩ E₁) (i.2 ∩ E₂) :=
      Disjoint.mono inter_subset_right inter_subset_right hEdisj
    dsimp only [Φ]
    have h1eq := hsplit i.1 h1sub
    have h2eq := hsplit i.2 h2sub
    calc (∑ e ∈ i.1 ∩ E₁ ∪ i.2 ∩ E₂, w' e) + ∑ e ∈ i.2 ∩ E₁ ∪ i.1 ∩ E₂, w' e
        = ((∑ e ∈ i.1 ∩ E₁, w' e) + ∑ e ∈ i.1 ∩ E₂, w' e) +
          ((∑ e ∈ i.2 ∩ E₁, w' e) + ∑ e ∈ i.2 ∩ E₂, w' e) := by
          rw [sum_union hd1, sum_union hd2]; ring
      _ = (∑ e ∈ i.1, w' e) + ∑ e ∈ i.2, w' e := by
          rw [← sum_union hd3, ← sum_union hd4, h1eq, h2eq]
  let r : E × E → ℝ := fun j => p (Φ j)
  have hbij_sum : ∀ f : E × E → ℝ, ∑ j ∈ T, f j = ∑ i ∈ S, f (Φ i) := fun f =>
    (sum_bij (fun i _ => Φ i) (fun i hi => hΦ_ST i hi)
      (fun i₁ hi₁ i₂ hi₂ heq => by
        have h1s := (mem_MF.mp (mem_product.mp hi₁).1).1
        have h1t := (mem_MF.mp (mem_product.mp hi₁).2).1
        have h2s := (mem_MF.mp (mem_product.mp hi₂).1).1
        have h2t := (mem_MF.mp (mem_product.mp hi₂).2).1
        rw [← hΦ_inv i₁ h1s h1t, ← hΦ_inv i₂ h2s h2t, heq])
      (fun j hj => by
        have h1 := (mem_MF.mp (mem_product.mp hj).1).1
        have h2 := (mem_MF.mp (mem_product.mp hj).2).1
        exact ⟨Φ j, hΦ_TS j hj, hΦ_inv j h1 h2⟩)
      (fun _ _ => rfl)).symm
  have hr_Φ : ∀ i ∈ S, r (Φ i) = p i := fun i hi => by
    have h1 := (mem_MF.mp (mem_product.mp hi).1).1
    have h2 := (mem_MF.mp (mem_product.mp hi).2).1
    dsimp [r]; rw [hΦ_inv i h1 h2]
  refine ⟨r, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj; exact (hp (Φ j) (hΦ_TS j hj)).le
  · change ∑ j ∈ T, r j = 1
    rw [hbij_sum r, sum_congr rfl hr_Φ]; exact hp1
  · intro w'
    change ∑ i ∈ S, p i * ((∑ e ∈ i.1, w' e) + ∑ e ∈ i.2, w' e) =
      ∑ j ∈ T, r j * ((∑ e ∈ j.1, w' e) + ∑ e ∈ j.2, w' e)
    rw [hbij_sum]
    exact sum_congr rfl fun i hi => by rw [hr_Φ i hi, hΦ_L w' i hi]
  · have hPeq : ∑ j ∈ T, negMulLog (r j) = ∑ i ∈ S, negMulLog (p i) := by
      rw [hbij_sum (fun j => negMulLog (r j))]
      exact sum_congr rfl fun i hi => by rw [hr_Φ i hi]
    have hCeq : ∑ j ∈ T, r j * ((CC j.1 : ℝ) + CC j.2) =
        ∑ i ∈ S, p i * ((CC i.1 : ℝ) + CC i.2) := by
      rw [hbij_sum (fun j => r j * ((CC j.1 : ℝ) + CC j.2))]
      exact sum_congr rfl fun i hi => by rw [hr_Φ i hi, hΦ_K i hi]
    change (∑ i ∈ S, negMulLog (p i)) - (∑ i ∈ S, p i * ((CC i.1 : ℝ) + CC i.2)) ≤
      (∑ j ∈ T, negMulLog (r j)) - (∑ j ∈ T, r j * ((CC j.1 : ℝ) + CC j.2))
    linarith
  · change ∑ j ∈ T, r j * ((CC j.1 : ℝ) + CC j.2) ≤ ∑ i ∈ S, p i * ((CC i.1 : ℝ) + CC i.2)
    rw [hbij_sum (fun j => r j * ((CC j.1 : ℝ) + CC j.2))]
    exact le_of_eq (sum_congr rfl fun i hi => by rw [hr_Φ i hi, hΦ_K i hi])

private lemma negMulLog_mul {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    negMulLog (a * b) = a * negMulLog b + b * negMulLog a := by
  rcases hb.eq_or_lt with rfl | hb'
  · simp [negMulLog_zero]
  · simp only [negMulLog_def, Real.log_mul ha.ne' hb'.ne']
    ring

/-- Embedding lemmas for vertex injection `e : Fin n' ↪ Fin n`. -/
private lemma conn_map_emb {n' n : ℕ} (e : Fin n' ↪ Fin n) (A : Finset (Sym2 (Fin n')))
    (x y : Fin n') :
    CE (e x) (e y) (A.map e.sym2Map) ↔ CE x y A := by
  have happ : ∀ p r : Fin n', e.sym2Map s(p, r) = s(e p, e r) := fun _ _ => rfl
  constructor
  · intro hc
    let f : Fin n → Option (spanningGraph A).ConnectedComponent := fun z =>
      if h : ∃ u : Fin n', e u = z then some ((spanningGraph A).connectedComponentMk h.choose) else none
    have hf : ∀ u v, s(u, v) ∈ A.map e.sym2Map → f u = f v := by
      intro u v huv
      obtain ⟨s, hs, hse⟩ := mem_map.mp huv
      induction s using Sym2.ind with | _ p r =>
        rw [happ] at hse
        rcases Sym2.eq_iff.mp hse with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hp : ∃ u', e u' = e p := ⟨p, rfl⟩
          have hr : ∃ u', e u' = e r := ⟨r, rfl⟩
          simp only [f, dif_pos hp, dif_pos hr]
          rw [e.injective hp.choose_spec, e.injective hr.choose_spec]
          exact congrArg some (SimpleGraph.ConnectedComponent.sound (mem_conn hs))
        · have hp : ∃ u', e u' = e p := ⟨p, rfl⟩
          have hr : ∃ u', e u' = e r := ⟨r, rfl⟩
          simp only [f, dif_pos hp, dif_pos hr]
          rw [e.injective hp.choose_spec, e.injective hr.choose_spec]
          exact congrArg some (SimpleGraph.ConnectedComponent.sound (mem_conn (Sym2.eq_swap ▸ hs)))
    have hEq := walk_const f hf hc
    have hx : ∃ u', e u' = e x := ⟨x, rfl⟩
    have hy : ∃ u', e u' = e y := ⟨y, rfl⟩
    simp only [f, dif_pos hx, dif_pos hy, Option.some.injEq] at hEq
    rw [e.injective hx.choose_spec, e.injective hy.choose_spec] at hEq
    exact SimpleGraph.ConnectedComponent.eq.mp hEq
  · intro hc
    let f : Fin n' → (spanningGraph (A.map e.sym2Map)).ConnectedComponent :=
      fun u => (spanningGraph (A.map e.sym2Map)).connectedComponentMk (e u)
    have hf : ∀ u v, s(u, v) ∈ A → f u = f v := fun u v huv =>
      SimpleGraph.ConnectedComponent.sound (mem_conn (mem_map.mpr ⟨s(u, v), huv, happ u v⟩))
    exact SimpleGraph.ConnectedComponent.eq.mp (walk_const f hf hc)

private lemma count_map_emb {n' n : ℕ} (e : Fin n' ↪ Fin n) (A : Finset (Sym2 (Fin n'))) :
    CC (A.map e.sym2Map) + n' = CC A + n := by
  have happ : ∀ p r : Fin n', e.sym2Map s(p, r) = s(e p, e r) := fun _ _ => rfl
  let G0 := spanningGraph (A.map e.sym2Map)
  let G' := spanningGraph A
  let imgV : Finset (Fin n) := univ.map e
  let C_in : Finset G0.ConnectedComponent := imgV.image G0.connectedComponentMk
  let C_out : Finset G0.ConnectedComponent := (univ \ imgV).image G0.connectedComponentMk
  have hiso : ∀ x y : Fin n, x ∉ imgV → CE x y (A.map e.sym2Map) → x = y := by
    intro x y hnx hc
    obtain ⟨γ⟩ := hc
    cases γ with
    | nil => rfl
    | cons h _ =>
      obtain ⟨s, _, hse⟩ := mem_map.mp h.1
      induction s using Sym2.ind with | _ p r =>
        rw [happ] at hse
        rcases Sym2.eq_iff.mp hse with ⟨h1, _⟩ | ⟨_, h1⟩
        · exact False.elim (hnx (mem_map.mpr ⟨p, mem_univ _, h1⟩))
        · exact False.elim (hnx (mem_map.mpr ⟨r, mem_univ _, h1⟩))
  have hdisj : Disjoint C_in C_out := by
    rw [disjoint_left]
    intro c h1 h2
    obtain ⟨x, hx, rfl⟩ := mem_image.mp h1
    obtain ⟨y, hy, hyEq⟩ := mem_image.mp h2
    have := hiso y x (mem_sdiff.mp hy).2 (SimpleGraph.ConnectedComponent.eq.mp hyEq)
    exact (mem_sdiff.mp hy).2 (this ▸ hx)
  have hunion : C_in ∪ C_out = univ := by
    ext c; simp only [mem_union, C_in, C_out, mem_image, mem_sdiff, mem_univ, true_and, iff_true]
    obtain ⟨x, rfl⟩ := Quot.exists_rep c
    by_cases hx : x ∈ imgV
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨x, hx, rfl⟩
  have hC_in_card : C_in.card = CC A := by
    rw [show CC A = (univ : Finset G'.ConnectedComponent).card by
      simp [CC, Nat.card_eq_fintype_card, G']]
    refine card_bij (fun c hc => G'.connectedComponentMk
      (Classical.choose (mem_map.mp (Classical.choose_spec (mem_image.mp hc)).1))) ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro c₁ hc₁ c₂ hc₂ heq
      have h1 := Classical.choose_spec (mem_image.mp hc₁)
      have h2 := Classical.choose_spec (mem_image.mp hc₂)
      have hm1 := Classical.choose_spec (mem_map.mp h1.1)
      have hm2 := Classical.choose_spec (mem_map.mp h2.1)
      have hce' : CE _ _ A := SimpleGraph.ConnectedComponent.eq.mp heq
      have hce0 : CE (e _) (e _) (A.map e.sym2Map) := (conn_map_emb e A _ _).mpr hce'
      rw [hm1.2, hm2.2] at hce0
      rw [← h1.2, ← h2.2]; exact SimpleGraph.ConnectedComponent.sound hce0
    · intro c' _
      obtain ⟨u, rfl⟩ := Quot.exists_rep c'
      have hmem : G0.connectedComponentMk (e u) ∈ C_in :=
        mem_image.mpr ⟨e u, mem_map.mpr ⟨u, mem_univ _, rfl⟩, rfl⟩
      refine ⟨G0.connectedComponentMk (e u), hmem, ?_⟩
      have h1 := Classical.choose_spec (mem_image.mp hmem)
      have hm1 := Classical.choose_spec (mem_map.mp h1.1)
      let u' := Classical.choose (mem_map.mp h1.1)
      have hce0 : CE (e u') (e u) (A.map e.sym2Map) := by
        change CE (e (Classical.choose (mem_map.mp h1.1))) (e u) (A.map e.sym2Map)
        rw [hm1.2]; exact SimpleGraph.ConnectedComponent.eq.mp h1.2
      exact SimpleGraph.ConnectedComponent.sound ((conn_map_emb e A u' u).mp hce0)
  have hC_out_card : C_out.card = n - n' := by
    rw [card_image_of_injOn (fun x hx y hy hxy => hiso x y (mem_sdiff.mp hx).2
      (SimpleGraph.ConnectedComponent.eq.mp hxy)),
      card_sdiff_of_subset (subset_univ imgV), card_univ, Fintype.card_fin, card_map, card_univ, Fintype.card_fin]
  have hn_le : n' ≤ n := by
    have := card_le_card (subset_univ imgV)
    simpa [imgV, Fintype.card_fin] using this
  have hcc0 : CC (A.map e.sym2Map) = (univ : Finset G0.ConnectedComponent).card := by
    simp [CC, Nat.card_eq_fintype_card, G0]
  rw [hcc0, ← hunion, card_union_of_disjoint hdisj, hC_in_card, hC_out_card]
  omega

/-- Transport of cold transfer property along a vertex permutation `σ : Fin n ≃ Fin n`. -/
private lemma transfer_map_perm {n : ℕ} (G : SimpleGraph (Fin n)) (a b c d : Fin n)
    (σ : Fin n ≃ Fin n) :
    ColdProp (SimpleGraph.comap σ.symm G) (σ a) (σ b) (σ c) (σ d) →
    ColdProp G a b c d := by
  intro hG' p hp hp1
  let G' : SimpleGraph (Fin n) := SimpleGraph.comap σ.symm G
  let E := Finset (Sym2 (Fin n))
  let emb : Sym2 (Fin n) ↪ Sym2 (Fin n) := σ.toEmbedding.sym2Map
  let embInv : Sym2 (Fin n) ↪ Sym2 (Fin n) := σ.symm.toEmbedding.sym2Map
  have hsub_fwd : ∀ A : E, A ⊆ G.edgeFinset → A.map emb ⊆ G'.edgeFinset := by
    intro A hA e he
    obtain ⟨s, hs, rfl⟩ := mem_map.mp he
    induction s using Sym2.ind with | _ x y =>
      have hxy : G.Adj x y := SimpleGraph.mem_edgeFinset.mp (hA hs)
      exact SimpleGraph.mem_edgeFinset.mpr (by change G.Adj (σ.symm (σ x)) (σ.symm (σ y)); simpa using hxy)
  have hsub_bwd : ∀ B : E, B ⊆ G'.edgeFinset → B.map embInv ⊆ G.edgeFinset := by
    intro B hB e he
    obtain ⟨s, hs, rfl⟩ := mem_map.mp he
    induction s using Sym2.ind with | _ x y =>
      have hxy : G.Adj (σ.symm x) (σ.symm y) := SimpleGraph.mem_edgeFinset.mp (hB hs)
      exact SimpleGraph.mem_edgeFinset.mpr hxy
  have hmap_inv : ∀ A : E, (A.map emb).map embInv = A := by
    intro A; ext e
    simp only [mem_map]
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      induction s using Sym2.ind with | _ x y =>
        change s(σ.symm (σ x), σ.symm (σ y)) ∈ A; simpa using hs
    · intro he
      refine ⟨emb e, ⟨e, he, rfl⟩, ?_⟩
      induction e using Sym2.ind with | _ x y =>
        change s(σ.symm (σ x), σ.symm (σ y)) = s(x, y); simp
  have hmap_inv' : ∀ A : E, (A.map embInv).map emb = A := by
    intro A; ext e
    simp only [mem_map]
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      induction s using Sym2.ind with | _ x y =>
        change s(σ (σ.symm x), σ (σ.symm y)) ∈ A; simpa using hs
    · intro he
      refine ⟨embInv e, ⟨e, he, rfl⟩, ?_⟩
      induction e using Sym2.ind with | _ x y =>
        change s(σ (σ.symm x), σ (σ.symm y)) = s(x, y); simp
  have hcount : ∀ A : E, CC (A.map emb) = CC A := fun A => by
    have h := count_map_emb σ.toEmbedding A
    exact Nat.add_right_cancel h
  let fwd : E × E → E × E := fun i => (i.1.map emb, i.2.map emb)
  let bwd : E × E → E × E := fun j => (j.1.map embInv, j.2.map embInv)
  have hfb : ∀ i, bwd (fwd i) = i := fun i => Prod.ext (hmap_inv i.1) (hmap_inv i.2)
  have hbf : ∀ j, fwd (bwd j) = j := fun j => Prod.ext (hmap_inv' j.1) (hmap_inv' j.2)
  let S := MF G (fun A => CE a b A ∧ ¬ CE c d A) ×ˢ MF G (fun A => CE c d A ∧ ¬ CE a b A)
  let T := MF G (fun A => CE a b A ∧ CE c d A) ×ˢ MF G (fun A => ¬ CE a b A ∧ ¬ CE c d A)
  let S' := MF G' (fun A => CE (σ a) (σ b) A ∧ ¬ CE (σ c) (σ d) A) ×ˢ
            MF G' (fun A => CE (σ c) (σ d) A ∧ ¬ CE (σ a) (σ b) A)
  let T' := MF G' (fun A => CE (σ a) (σ b) A ∧ CE (σ c) (σ d) A) ×ˢ
            MF G' (fun A => ¬ CE (σ a) (σ b) A ∧ ¬ CE (σ c) (σ d) A)
  have hfwd_S : ∀ i ∈ S, fwd i ∈ S' := by
    intro i hi
    obtain ⟨h1, h2⟩ := mem_product.mp hi
    obtain ⟨h1sub, h1a, h1b⟩ := mem_MF.mp h1
    obtain ⟨h2sub, h2a, h2b⟩ := mem_MF.mp h2
    refine mem_product.mpr ⟨mem_MF.mpr ⟨hsub_fwd i.1 h1sub, ?_, ?_⟩, mem_MF.mpr ⟨hsub_fwd i.2 h2sub, ?_, ?_⟩⟩
    · exact (conn_map_emb σ.toEmbedding i.1 a b).mpr h1a
    · exact mt (conn_map_emb σ.toEmbedding i.1 c d).mp h1b
    · exact (conn_map_emb σ.toEmbedding i.2 c d).mpr h2a
    · exact mt (conn_map_emb σ.toEmbedding i.2 a b).mp h2b
  have hbwd_S' : ∀ j ∈ S', bwd j ∈ S := by
    intro j hj
    obtain ⟨h1, h2⟩ := mem_product.mp hj
    obtain ⟨h1sub, h1a, h1b⟩ := mem_MF.mp h1
    obtain ⟨h2sub, h2a, h2b⟩ := mem_MF.mp h2
    refine mem_product.mpr ⟨mem_MF.mpr ⟨hsub_bwd j.1 h1sub, ?_, ?_⟩, mem_MF.mpr ⟨hsub_bwd j.2 h2sub, ?_, ?_⟩⟩
    · rw [← conn_map_emb σ.toEmbedding _ a b, hmap_inv']; exact h1a
    · rw [← conn_map_emb σ.toEmbedding _ c d, hmap_inv']; exact h1b
    · rw [← conn_map_emb σ.toEmbedding _ c d, hmap_inv']; exact h2a
    · rw [← conn_map_emb σ.toEmbedding _ a b, hmap_inv']; exact h2b
  have hfwd_T : ∀ i ∈ T, fwd i ∈ T' := by
    intro i hi
    obtain ⟨h1, h2⟩ := mem_product.mp hi
    obtain ⟨h1sub, h1a, h1b⟩ := mem_MF.mp h1
    obtain ⟨h2sub, h2a, h2b⟩ := mem_MF.mp h2
    refine mem_product.mpr ⟨mem_MF.mpr ⟨hsub_fwd i.1 h1sub, ?_, ?_⟩, mem_MF.mpr ⟨hsub_fwd i.2 h2sub, ?_, ?_⟩⟩
    · exact (conn_map_emb σ.toEmbedding i.1 a b).mpr h1a
    · exact (conn_map_emb σ.toEmbedding i.1 c d).mpr h1b
    · exact mt (conn_map_emb σ.toEmbedding i.2 a b).mp h2a
    · exact mt (conn_map_emb σ.toEmbedding i.2 c d).mp h2b
  have hbwd_T' : ∀ j ∈ T', bwd j ∈ T := by
    intro j hj
    obtain ⟨h1, h2⟩ := mem_product.mp hj
    obtain ⟨h1sub, h1a, h1b⟩ := mem_MF.mp h1
    obtain ⟨h2sub, h2a, h2b⟩ := mem_MF.mp h2
    refine mem_product.mpr ⟨mem_MF.mpr ⟨hsub_bwd j.1 h1sub, ?_, ?_⟩, mem_MF.mpr ⟨hsub_bwd j.2 h2sub, ?_, ?_⟩⟩
    · rw [← conn_map_emb σ.toEmbedding _ a b, hmap_inv']; exact h1a
    · rw [← conn_map_emb σ.toEmbedding _ c d, hmap_inv']; exact h1b
    · rw [← conn_map_emb σ.toEmbedding _ a b, hmap_inv']; exact h2a
    · rw [← conn_map_emb σ.toEmbedding _ c d, hmap_inv']; exact h2b
  have hsumS : ∀ f : E × E → ℝ, ∑ j ∈ S', f j = ∑ i ∈ S, f (fwd i) := fun f =>
    (sum_bij (fun i _ => fwd i) hfwd_S (fun i₁ _ i₂ _ h => by rw [← hfb i₁, ← hfb i₂, h])
      (fun j hj => ⟨bwd j, hbwd_S' j hj, hbf j⟩) (fun _ _ => rfl)).symm
  have hsumT : ∀ f : E × E → ℝ, ∑ j ∈ T', f j = ∑ i ∈ T, f (fwd i) := fun f =>
    (sum_bij (fun i _ => fwd i) hfwd_T (fun i₁ _ i₂ _ h => by rw [← hfb i₁, ← hfb i₂, h])
      (fun j hj => ⟨bwd j, hbwd_T' j hj, hbf j⟩) (fun _ _ => rfl)).symm
  let p' : E × E → ℝ := fun j => p (bwd j)
  have hp' : ∀ j ∈ S', 0 < p' j := fun j hj => hp (bwd j) (hbwd_S' j hj)
  have hp'1 : ∑ j ∈ S', p' j = 1 := by
    rw [hsumS]; simp only [p', hfb]; exact hp1
  obtain ⟨r', hr', hr'1, hL', hF', hP'⟩ := hG' p' hp' hp'1
  let r : E × E → ℝ := fun i => r' (fwd i)
  refine ⟨r, fun i hi => hr' (fwd i) (hfwd_T i hi), ?_, ?_, ?_, ?_⟩
  · change ∑ i ∈ T, r i = 1
    rw [← hsumT r']; exact hr'1
  · intro w
    let w' : Sym2 (Fin n) → ℝ := fun e => w (embInv e)
    have hL_eq : ∀ i : E × E,
        ((∑ e ∈ (fwd i).1, w' e) + ∑ e ∈ (fwd i).2, w' e) =
        ((∑ e ∈ i.1, w e) + ∑ e ∈ i.2, w e) := by
      intro i
      dsimp only [fwd, w']
      rw [sum_map, sum_map]
      have hcomp : ∀ e, embInv (emb e) = e := fun e => by
        induction e using Sym2.ind with | _ x y =>
          change s(σ.symm (σ x), σ.symm (σ y)) = s(x, y); simp
      simp [hcomp]
    have hEq := hL' w'
    change ∑ j ∈ S', p' j * ((∑ e ∈ j.1, w' e) + ∑ e ∈ j.2, w' e) =
      ∑ j ∈ T', r' j * ((∑ e ∈ j.1, w' e) + ∑ e ∈ j.2, w' e) at hEq
    rw [hsumS, hsumT] at hEq
    simpa only [p', r, hfb, hL_eq] using hEq
  · have hPeqS : ∑ j ∈ S', negMulLog (p' j) = ∑ i ∈ S, negMulLog (p i) := by
      rw [hsumS]; simp only [p', hfb]
    have hPeqT : ∑ j ∈ T', negMulLog (r' j) = ∑ i ∈ T, negMulLog (r i) := by
      rw [hsumT]
    have hCeqS : ∑ j ∈ S', p' j * ((CC j.1 : ℝ) + CC j.2) =
        ∑ i ∈ S, p i * ((CC i.1 : ℝ) + CC i.2) := by
      rw [hsumS]; simp only [p', hfb, fwd, hcount]
    have hCeqT : ∑ j ∈ T', r' j * ((CC j.1 : ℝ) + CC j.2) =
        ∑ i ∈ T, r i * ((CC i.1 : ℝ) + CC i.2) := by
      rw [hsumT]; simp only [r, fwd, hcount]
    change (∑ j ∈ S', negMulLog (p' j)) - (∑ j ∈ S', p' j * ((CC j.1 : ℝ) + CC j.2)) ≤
      (∑ j ∈ T', negMulLog (r' j)) - (∑ j ∈ T', r' j * ((CC j.1 : ℝ) + CC j.2)) at hF'
    change (∑ i ∈ S, negMulLog (p i)) - (∑ i ∈ S, p i * ((CC i.1 : ℝ) + CC i.2)) ≤
      (∑ i ∈ T, negMulLog (r i)) - (∑ i ∈ T, r i * ((CC i.1 : ℝ) + CC i.2))
    linarith
  · have hCeqS : ∑ j ∈ S', p' j * ((CC j.1 : ℝ) + CC j.2) =
        ∑ i ∈ S, p i * ((CC i.1 : ℝ) + CC i.2) := by
      rw [hsumS]; simp only [p', hfb, fwd, hcount]
    have hCeqT : ∑ j ∈ T', r' j * ((CC j.1 : ℝ) + CC j.2) =
        ∑ i ∈ T, r i * ((CC i.1 : ℝ) + CC i.2) := by
      rw [hsumT]; simp only [r, fwd, hcount]
    change ∑ j ∈ T', r' j * ((CC j.1 : ℝ) + CC j.2) ≤ ∑ j ∈ S', p' j * ((CC j.1 : ℝ) + CC j.2) at hP'
    change ∑ i ∈ T, r i * ((CC i.1 : ℝ) + CC i.2) ≤ ∑ i ∈ S, p i * ((CC i.1 : ℝ) + CC i.2)
    linarith

set_option maxHeartbeats 800000 in
/-- Conditional reduction eliminating an unmarked dangling 1-vertex block. -/
private lemma transfer_of_dangling {n : ℕ} (G : SimpleGraph (Fin n)) (a b c d v₀ w : Fin n)
    (_hva : v₀ ≠ a) (_hvb : v₀ ≠ b) (_hvc : v₀ ≠ c) (_hvd : v₀ ≠ d) (hwv : w ≠ v₀)
    (hsep : ∀ t : Fin n, (t = a ∨ t = b ∨ t = c ∨ t = d) → ∀ γ : G.Walk v₀ t, w ∈ γ.support)
    (ih : ∀ (n' : ℕ), n' < n → ∀ (G' : SimpleGraph (Fin n')) (a' b' c' d' : Fin n'),
      a' ≠ b' → a' ≠ c' → a' ≠ d' → b' ≠ c' → b' ≠ d' → c' ≠ d' → ColdProp G' a' b' c' d')
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ColdProp G a b c d := by
  intro p hp hp1
  let E := Finset (Sym2 (Fin n))
  let S := MF G (fun A => CE a b A ∧ ¬ CE c d A) ×ˢ MF G (fun A => CE c d A ∧ ¬ CE a b A)
  let T := MF G (fun A => CE a b A ∧ CE c d A) ×ˢ MF G (fun A => ¬ CE a b A ∧ ¬ CE c d A)
  let K := fun i : E × E => (CC i.1 : ℝ) + CC i.2
  let L := fun (w' : Sym2 (Fin n) → ℝ) (i : E × E) => (∑ e ∈ i.1, w' e) + ∑ e ∈ i.2, w' e
  let V_out : Fin n → Prop := fun x => x = w ∨ ∃ γ : G.Walk v₀ x, w ∉ γ.support
  let V_in : Fin n → Prop := fun x => x = w ∨ ¬ V_out x
  have hw_out : V_out w := Or.inl rfl
  have hw_in : V_in w := Or.inl rfl
  have hcov : ∀ x, V_in x ∨ V_out x := fun x => by
    by_cases h : V_out x; exact Or.inr h; exact Or.inl (Or.inr h)
  have hinter : ∀ x, V_in x ∧ V_out x → x = w := fun x ⟨h1, h2⟩ => h1.resolve_right (not_not.mpr h2)
  have hv0_out : V_out v₀ := Or.inr ⟨SimpleGraph.Walk.nil, by simp [hwv]⟩
  have hv0_nin : ¬ V_in v₀ := fun h => hwv (hinter v₀ ⟨h, hv0_out⟩).symm
  have hterm_in : ∀ t : Fin n, (t = a ∨ t = b ∨ t = c ∨ t = d) → V_in t := by
    intro t ht
    by_cases htw : t = w; exact Or.inl htw
    refine Or.inr fun hout => ?_
    rcases hout with htw' | ⟨γ, hnw⟩
    · exact htw htw'
    · exact hnw (hsep t ht γ)
  have ha_in : V_in a := hterm_in a (Or.inl rfl)
  have hb_in : V_in b := hterm_in b (Or.inr (Or.inl rfl))
  have hc_in : V_in c := hterm_in c (Or.inr (Or.inr (Or.inl rfl)))
  have hd_in : V_in d := hterm_in d (Or.inr (Or.inr (Or.inr rfl)))
  have hno_cross : ∀ u v, G.Adj u v → V_out u → u ≠ w → V_out v := by
    intro u v huv hu huw
    rcases hu with rfl | ⟨γ, hnw⟩
    · exact False.elim (huw rfl)
    · by_cases hvw : v = w
      · exact Or.inl hvw
      · refine Or.inr ⟨γ.concat huv, ?_⟩
        rw [SimpleGraph.Walk.support_concat]; simp [hnw, Ne.symm hvw]
  let E_in : E := G.edgeFinset.filter fun e => ∀ x ∈ e, V_in x
  let E_out : E := G.edgeFinset \ E_in
  have hEdisj : Disjoint E_in E_out := disjoint_sdiff
  have hEunion : E_in ∪ E_out = G.edgeFinset := union_sdiff_of_subset (filter_subset _ _)
  have hE_in : ∀ u v, s(u, v) ∈ E_in → V_in u ∧ V_in v := fun u v h =>
    ⟨(mem_filter.mp h).2 u (Sym2.mem_mk_left u v), (mem_filter.mp h).2 v (Sym2.mem_mk_right u v)⟩
  have hE_out : ∀ u v, s(u, v) ∈ E_out → V_out u ∧ V_out v := by
    intro u v h
    obtain ⟨hG, hnot⟩ := mem_sdiff.mp h
    have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp hG
    have hnotall : ¬ (V_in u ∧ V_in v) := fun ⟨hu1, hv1⟩ => hnot (mem_filter.mpr ⟨hG, fun x hx => by
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption⟩)
    by_cases hu : V_out u
    · by_cases huw : u = w
      · subst huw
        have hv : ¬ V_in v := fun hv => hnotall ⟨hw_in, hv⟩
        exact ⟨hw_out, (hcov v).resolve_left hv⟩
      · exact ⟨hu, hno_cross u v hadj hu huw⟩
    · have hv : V_out v := (hcov v).resolve_left fun hv => hnotall ⟨Or.inr hu, hv⟩
      have hvw : v = w := by by_contra hne; exact hu (hno_cross v u hadj.symm hv hne)
      exact ⟨False.elim (hnotall ⟨Or.inr hu, hvw ▸ hw_in⟩), hv⟩
  let VinSet : Finset (Fin n) := univ.filter V_in
  let n' : ℕ := VinSet.card
  have hn'_lt : n' < n := by
    have hss : VinSet ⊂ univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨subset_univ _, fun h => hv0_nin (mem_filter.mp (h ▸ mem_univ v₀)).2⟩
    simpa [n', Fintype.card_fin] using card_lt_card hss
  let eqV : {x : Fin n // x ∈ VinSet} ≃ Fin n' := Fintype.equivFinOfCardEq (by simp [n'])
  let embV : Fin n' ↪ Fin n := ⟨fun i => (eqV.symm i).1, fun i j h => eqV.symm.injective (Subtype.ext h)⟩
  have hembV_in : ∀ i : Fin n', V_in (embV i) := fun i => (mem_filter.mp (eqV.symm i).2).2
  let G' : SimpleGraph (Fin n') := SimpleGraph.comap embV G
  let a' : Fin n' := eqV ⟨a, mem_filter.mpr ⟨mem_univ _, ha_in⟩⟩
  let b' : Fin n' := eqV ⟨b, mem_filter.mpr ⟨mem_univ _, hb_in⟩⟩
  let c' : Fin n' := eqV ⟨c, mem_filter.mpr ⟨mem_univ _, hc_in⟩⟩
  let d' : Fin n' := eqV ⟨d, mem_filter.mpr ⟨mem_univ _, hd_in⟩⟩
  have hea' : embV a' = a := by change (eqV.symm (eqV ⟨a, _⟩)).1 = a; rw [eqV.symm_apply_apply]
  have heb' : embV b' = b := by change (eqV.symm (eqV ⟨b, _⟩)).1 = b; rw [eqV.symm_apply_apply]
  have hec' : embV c' = c := by change (eqV.symm (eqV ⟨c, _⟩)).1 = c; rw [eqV.symm_apply_apply]
  have hed' : embV d' = d := by change (eqV.symm (eqV ⟨d, _⟩)).1 = d; rw [eqV.symm_apply_apply]
  have hG'_edges : G'.edgeFinset.map embV.sym2Map = E_in := by
    ext e
    induction e using Sym2.ind with | _ u v =>
      simp only [mem_map, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, G', E_in, mem_filter]
      constructor
      · rintro ⟨s, hs, hse⟩
        induction s using Sym2.ind with | _ x y =>
          change s(embV x, embV y) = s(u, v) at hse
          have hxy : G.Adj (embV x) (embV y) := hs
          rcases Sym2.eq_iff.mp hse with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨hxy, fun z hz => ?_⟩
            rcases Sym2.mem_iff.mp hz with rfl | rfl; exact hembV_in x; exact hembV_in y
          · refine ⟨hxy.symm, fun z hz => ?_⟩
            rcases Sym2.mem_iff.mp hz with rfl | rfl; exact hembV_in y; exact hembV_in x
      · rintro ⟨hG, hall⟩
        have hu : u ∈ VinSet := mem_filter.mpr ⟨mem_univ _, hall u (Sym2.mem_mk_left u v)⟩
        have hv : v ∈ VinSet := mem_filter.mpr ⟨mem_univ _, hall v (Sym2.mem_mk_right u v)⟩
        have heu : embV (eqV ⟨u, hu⟩) = u := by change (eqV.symm (eqV ⟨u, hu⟩)).1 = u; rw [eqV.symm_apply_apply]
        have hev : embV (eqV ⟨v, hv⟩) = v := by change (eqV.symm (eqV ⟨v, hv⟩)).1 = v; rw [eqV.symm_apply_apply]
        refine ⟨s(eqV ⟨u, hu⟩, eqV ⟨v, hv⟩), ?_, ?_⟩
        · change G.Adj (embV (eqV ⟨u, hu⟩)) (embV (eqV ⟨v, hv⟩)); rwa [heu, hev]
        · change s(embV (eqV ⟨u, hu⟩), embV (eqV ⟨v, hv⟩)) = s(u, v); rw [heu, hev]
  let E' := Finset (Sym2 (Fin n'))
  let S' := MF G' (fun A => CE a' b' A ∧ ¬ CE c' d' A) ×ˢ MF G' (fun A => CE c' d' A ∧ ¬ CE a' b' A)
  let T' := MF G' (fun A => CE a' b' A ∧ CE c' d' A) ×ˢ MF G' (fun A => ¬ CE a' b' A ∧ ¬ CE c' d' A)
  let Out := E_out.powerset ×ˢ E_out.powerset
  let join : (E' × E') × (E × E) → E × E :=
    fun x => (x.1.1.map embV.sym2Map ∪ x.2.1, x.1.2.map embV.sym2Map ∪ x.2.2)
  have hdisj_img : ∀ (A' : E') (A_out : E), A' ⊆ G'.edgeFinset → A_out ⊆ E_out →
      Disjoint (A'.map embV.sym2Map) A_out := fun A' A_out h1 h2 =>
    Disjoint.mono (by rw [← hG'_edges]; exact map_subset_map.mpr h1) h2 hEdisj
  have hjoin_inter : ∀ (A' : E') (A_out : E), A' ⊆ G'.edgeFinset → A_out ⊆ E_out →
      (A'.map embV.sym2Map ∪ A_out) ∩ E_in = A'.map embV.sym2Map ∧
      (A'.map embV.sym2Map ∪ A_out) ∩ E_out = A_out := by
    intro A' A_out h1 h2
    have hsub_in : A'.map embV.sym2Map ⊆ E_in := by rw [← hG'_edges]; exact map_subset_map.mpr h1
    constructor
    · rw [union_inter_distrib_right, inter_eq_left.mpr hsub_in,
        disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left h2 hEdisj.symm), union_empty]
    · rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hsub_in hEdisj),
        empty_union, inter_eq_left.mpr h2]
  have hjoin_conn : ∀ (A' : E') (A_out : E), A' ⊆ G'.edgeFinset → A_out ⊆ E_out →
      (CE a b (A'.map embV.sym2Map ∪ A_out) ↔ CE a' b' A') ∧
      (CE c d (A'.map embV.sym2Map ∪ A_out) ↔ CE c' d' A') := by
    intro A' A_out h1 h2
    have hsub : A'.map embV.sym2Map ∪ A_out ⊆ E_in ∪ E_out :=
      union_subset_union (by rw [← hG'_edges]; exact map_subset_map.mpr h1) h2
    obtain ⟨hi1, _⟩ := hjoin_inter A' A_out h1 h2
    constructor
    · rw [cut_conn_left V_in V_out w hw_in hw_out hinter hsub hE_in hE_out ha_in hb_in, hi1,
        ← hea', ← heb', conn_map_emb]
    · rw [cut_conn_left V_in V_out w hw_in hw_out hinter hsub hE_in hE_out hc_in hd_in, hi1,
        ← hec', ← hed', conn_map_emb]
  have hjoin_K : ∀ (i : E' × E') (σ : E × E),
      i.1 ⊆ G'.edgeFinset → i.2 ⊆ G'.edgeFinset → σ.1 ⊆ E_out → σ.2 ⊆ E_out →
      K (join (i, σ)) = ((CC i.1 : ℝ) + CC i.2) + ((CC σ.1 : ℝ) + CC σ.2 - 2 * (n' : ℝ)) := by
    intro i σ h1 h2 hs1 hs2
    have hsub1 : i.1.map embV.sym2Map ∪ σ.1 ⊆ E_in ∪ E_out :=
      union_subset_union (by rw [← hG'_edges]; exact map_subset_map.mpr h1) hs1
    have hsub2 : i.2.map embV.sym2Map ∪ σ.2 ⊆ E_in ∪ E_out :=
      union_subset_union (by rw [← hG'_edges]; exact map_subset_map.mpr h2) hs2
    obtain ⟨hi1, ho1⟩ := hjoin_inter i.1 σ.1 h1 hs1
    obtain ⟨hi2, ho2⟩ := hjoin_inter i.2 σ.2 h2 hs2
    have hc1 := cut_componentCount V_in V_out w hw_in hw_out hcov hinter hsub1 hE_in hE_out
    have hc2 := cut_componentCount V_in V_out w hw_in hw_out hcov hinter hsub2 hE_in hE_out
    rw [hi1, ho1] at hc1; rw [hi2, ho2] at hc2
    have he1 := count_map_emb embV i.1
    have he2 := count_map_emb embV i.2
    have hnat1 : CC (i.1.map embV.sym2Map ∪ σ.1) + n' = CC i.1 + CC σ.1 := by omega
    have hnat2 : CC (i.2.map embV.sym2Map ∪ σ.2) + n' = CC i.2 + CC σ.2 := by omega
    have hreal1 : (CC (i.1.map embV.sym2Map ∪ σ.1) : ℝ) + n' = (CC i.1 : ℝ) + CC σ.1 := by exact_mod_cast hnat1
    have hreal2 : (CC (i.2.map embV.sym2Map ∪ σ.2) : ℝ) + n' = (CC i.2 : ℝ) + CC σ.2 := by exact_mod_cast hnat2
    dsimp only [K, join]
    linarith
  have hjoin_S : ∀ x ∈ S' ×ˢ Out, join x ∈ S := by
    intro ⟨i, σ⟩ hx
    obtain ⟨hi, hσ⟩ := mem_product.mp hx
    obtain ⟨h1, h2⟩ := mem_product.mp hi
    obtain ⟨h1sub, h1X, h1nY⟩ := mem_MF.mp h1
    obtain ⟨h2sub, h2Y, h2nX⟩ := mem_MF.mp h2
    obtain ⟨hs1, hs2⟩ := mem_product.mp hσ
    have hs1sub := mem_powerset.mp hs1
    have hs2sub := mem_powerset.mp hs2
    have jc1 := hjoin_conn i.1 σ.1 h1sub hs1sub
    have jc2 := hjoin_conn i.2 σ.2 h2sub hs2sub
    refine mem_product.mpr ⟨mem_MF.mpr ⟨?_, jc1.1.mpr h1X, mt jc1.2.mp h1nY⟩,
      mem_MF.mpr ⟨?_, jc2.2.mpr h2Y, mt jc2.1.mp h2nX⟩⟩
    · rw [← hEunion]; exact union_subset_union (by rw [← hG'_edges]; exact map_subset_map.mpr h1sub) hs1sub
    · rw [← hEunion]; exact union_subset_union (by rw [← hG'_edges]; exact map_subset_map.mpr h2sub) hs2sub
  have hjoin_T : ∀ x ∈ T' ×ˢ Out, join x ∈ T := by
    intro ⟨i, σ⟩ hx
    obtain ⟨hi, hσ⟩ := mem_product.mp hx
    obtain ⟨h1, h2⟩ := mem_product.mp hi
    obtain ⟨h1sub, h1X, h1Y⟩ := mem_MF.mp h1
    obtain ⟨h2sub, h2nX, h2nY⟩ := mem_MF.mp h2
    obtain ⟨hs1, hs2⟩ := mem_product.mp hσ
    have hs1sub := mem_powerset.mp hs1
    have hs2sub := mem_powerset.mp hs2
    have jc1 := hjoin_conn i.1 σ.1 h1sub hs1sub
    have jc2 := hjoin_conn i.2 σ.2 h2sub hs2sub
    refine mem_product.mpr ⟨mem_MF.mpr ⟨?_, jc1.1.mpr h1X, jc1.2.mpr h1Y⟩,
      mem_MF.mpr ⟨?_, mt jc2.1.mp h2nX, mt jc2.2.mp h2nY⟩⟩
    · rw [← hEunion]; exact union_subset_union (by rw [← hG'_edges]; exact map_subset_map.mpr h1sub) hs1sub
    · rw [← hEunion]; exact union_subset_union (by rw [← hG'_edges]; exact map_subset_map.mpr h2sub) hs2sub
  have hjoin_inj : ∀ {x₁ x₂ : (E' × E') × (E × E)},
      x₁.1.1 ⊆ G'.edgeFinset → x₁.1.2 ⊆ G'.edgeFinset → x₁.2.1 ⊆ E_out → x₁.2.2 ⊆ E_out →
      x₂.1.1 ⊆ G'.edgeFinset → x₂.1.2 ⊆ G'.edgeFinset → x₂.2.1 ⊆ E_out → x₂.2.2 ⊆ E_out →
      join x₁ = join x₂ → x₁ = x₂ := by
    intro ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩ ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩ ha1 hb1 hc1 hd1 ha2 hb2 hc2 hd2 heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    have h1i := congrArg (· ∩ E_in) h1
    have h1o := congrArg (· ∩ E_out) h1
    have h2i := congrArg (· ∩ E_in) h2
    have h2o := congrArg (· ∩ E_out) h2
    rw [(hjoin_inter a1 c1 ha1 hc1).1, (hjoin_inter a2 c2 ha2 hc2).1] at h1i
    rw [(hjoin_inter a1 c1 ha1 hc1).2, (hjoin_inter a2 c2 ha2 hc2).2] at h1o
    rw [(hjoin_inter b1 d1 hb1 hd1).1, (hjoin_inter b2 d2 hb2 hd2).1] at h2i
    rw [(hjoin_inter b1 d1 hb1 hd1).2, (hjoin_inter b2 d2 hb2 hd2).2] at h2o
    exact Prod.ext (Prod.ext (map_inj.mp h1i) (map_inj.mp h2i)) (Prod.ext h1o h2o)
  have hdecomp : ∀ A ⊆ G.edgeFinset, ∃ A' ⊆ G'.edgeFinset,
      A'.map embV.sym2Map = A ∩ E_in ∧ A = A'.map embV.sym2Map ∪ (A ∩ E_out) := by
    intro A hA
    have hsub : A ∩ E_in ⊆ G'.edgeFinset.map embV.sym2Map := by rw [hG'_edges]; exact inter_subset_right
    obtain ⟨A', hA'sub, hA'eq⟩ := subset_map_iff.mp hsub
    refine ⟨A', hA'sub, hA'eq.symm, ?_⟩
    rw [← hA'eq, ← inter_union_distrib_left, hEunion, inter_eq_left.mpr hA]
  have hsum_S_bij : ∀ f : E × E → ℝ, ∑ z ∈ S, f z = ∑ σ ∈ Out, ∑ i ∈ S', f (join (i, σ)) := by
    intro f
    rw [sum_comm, ← sum_product']
    refine (sum_bij (fun x _ => join x) hjoin_S ?_ ?_ (fun _ _ => rfl)).symm
    · intro x₁ hx₁ x₂ hx₂ heq
      obtain ⟨h1, hs1⟩ := mem_product.mp hx₁
      obtain ⟨h2, hs2⟩ := mem_product.mp hx₂
      exact hjoin_inj
        (mem_MF.mp (mem_product.mp h1).1).1 (mem_MF.mp (mem_product.mp h1).2).1
        (mem_powerset.mp (mem_product.mp hs1).1) (mem_powerset.mp (mem_product.mp hs1).2)
        (mem_MF.mp (mem_product.mp h2).1).1 (mem_MF.mp (mem_product.mp h2).2).1
        (mem_powerset.mp (mem_product.mp hs2).1) (mem_powerset.mp (mem_product.mp hs2).2) heq
    · intro z hz
      obtain ⟨h1, h2⟩ := mem_product.mp hz
      obtain ⟨h1sub, h1X, h1nY⟩ := mem_MF.mp h1
      obtain ⟨h2sub, h2Y, h2nX⟩ := mem_MF.mp h2
      obtain ⟨A', hA'sub, _, hAz⟩ := hdecomp z.1 h1sub
      obtain ⟨B', hB'sub, _, hBz⟩ := hdecomp z.2 h2sub
      have hs1 : z.1 ∩ E_out ⊆ E_out := inter_subset_right
      have hs2 : z.2 ∩ E_out ⊆ E_out := inter_subset_right
      have jc1 := hjoin_conn A' (z.1 ∩ E_out) hA'sub hs1
      have jc2 := hjoin_conn B' (z.2 ∩ E_out) hB'sub hs2
      rw [← hAz] at jc1; rw [← hBz] at jc2
      refine ⟨((A', B'), (z.1 ∩ E_out, z.2 ∩ E_out)),
        mem_product.mpr ⟨mem_product.mpr
          ⟨mem_MF.mpr ⟨hA'sub, jc1.1.mp h1X, mt jc1.2.mpr h1nY⟩,
           mem_MF.mpr ⟨hB'sub, jc2.2.mp h2Y, mt jc2.1.mpr h2nX⟩⟩,
          mem_product.mpr ⟨mem_powerset.mpr hs1, mem_powerset.mpr hs2⟩⟩,
        Prod.ext hAz.symm hBz.symm⟩
  have hsum_T_bij : ∀ f : E × E → ℝ, ∑ z ∈ T, f z = ∑ σ ∈ Out, ∑ i ∈ T', f (join (i, σ)) := by
    intro f
    rw [sum_comm, ← sum_product']
    refine (sum_bij (fun x _ => join x) hjoin_T ?_ ?_ (fun _ _ => rfl)).symm
    · intro x₁ hx₁ x₂ hx₂ heq
      obtain ⟨h1, hs1⟩ := mem_product.mp hx₁
      obtain ⟨h2, hs2⟩ := mem_product.mp hx₂
      exact hjoin_inj
        (mem_MF.mp (mem_product.mp h1).1).1 (mem_MF.mp (mem_product.mp h1).2).1
        (mem_powerset.mp (mem_product.mp hs1).1) (mem_powerset.mp (mem_product.mp hs1).2)
        (mem_MF.mp (mem_product.mp h2).1).1 (mem_MF.mp (mem_product.mp h2).2).1
        (mem_powerset.mp (mem_product.mp hs2).1) (mem_powerset.mp (mem_product.mp hs2).2) heq
    · intro z hz
      obtain ⟨h1, h2⟩ := mem_product.mp hz
      obtain ⟨h1sub, h1X, h1Y⟩ := mem_MF.mp h1
      obtain ⟨h2sub, h2nX, h2nY⟩ := mem_MF.mp h2
      obtain ⟨A', hA'sub, _, hAz⟩ := hdecomp z.1 h1sub
      obtain ⟨B', hB'sub, _, hBz⟩ := hdecomp z.2 h2sub
      have hs1 : z.1 ∩ E_out ⊆ E_out := inter_subset_right
      have hs2 : z.2 ∩ E_out ⊆ E_out := inter_subset_right
      have jc1 := hjoin_conn A' (z.1 ∩ E_out) hA'sub hs1
      have jc2 := hjoin_conn B' (z.2 ∩ E_out) hB'sub hs2
      rw [← hAz] at jc1; rw [← hBz] at jc2
      refine ⟨((A', B'), (z.1 ∩ E_out, z.2 ∩ E_out)),
        mem_product.mpr ⟨mem_product.mpr
          ⟨mem_MF.mpr ⟨hA'sub, jc1.1.mp h1X, jc1.2.mp h1Y⟩,
           mem_MF.mpr ⟨hB'sub, mt jc2.1.mpr h2nX, mt jc2.2.mpr h2nY⟩⟩,
          mem_product.mpr ⟨mem_powerset.mpr hs1, mem_powerset.mpr hs2⟩⟩,
        Prod.ext hAz.symm hBz.symm⟩
  have hS'_ne : S'.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have h0 : ∑ z ∈ S, p z = 0 := by rw [hsum_S_bij, hne]; simp
    have hp1' : ∑ z ∈ S, p z = 1 := hp1
    linarith
  let α : E × E → ℝ := fun σ => ∑ i ∈ S', p (join (i, σ))
  have hα_pos : ∀ σ ∈ Out, 0 < α σ := fun σ hσ =>
    sum_pos (fun i hi => hp _ (hjoin_S (i, σ) (mem_product.mpr ⟨hi, hσ⟩))) hS'_ne
  have hα_sum : ∑ σ ∈ Out, α σ = 1 := by
    rw [← hsum_S_bij p]; exact hp1
  have ha'b' : a' ≠ b' := fun h => hab (by rw [← hea', ← heb', h])
  have ha'c' : a' ≠ c' := fun h => hac (by rw [← hea', ← hec', h])
  have ha'd' : a' ≠ d' := fun h => had (by rw [← hea', ← hed', h])
  have hb'c' : b' ≠ c' := fun h => hbc (by rw [← heb', ← hec', h])
  have hb'd' : b' ≠ d' := fun h => hbd (by rw [← heb', ← hed', h])
  have hc'd' : c' ≠ d' := fun h => hcd (by rw [← hec', ← hed', h])
  have hchild : ∀ σ ∈ Out, ∃ rσ : E' × E' → ℝ,
      (∀ i ∈ T', 0 ≤ rσ i) ∧ (∑ i ∈ T', rσ i) = 1 ∧
      (∀ (w' : Sym2 (Fin n') → ℝ),
        ∑ i ∈ S', (p (join (i, σ)) / α σ) * ((∑ e ∈ i.1, w' e) + ∑ e ∈ i.2, w' e) =
        ∑ i ∈ T', rσ i * ((∑ e ∈ i.1, w' e) + ∑ e ∈ i.2, w' e)) ∧
      (∑ i ∈ S', negMulLog (p (join (i, σ)) / α σ)) -
        (∑ i ∈ S', (p (join (i, σ)) / α σ) * ((CC i.1 : ℝ) + CC i.2)) ≤
      (∑ i ∈ T', negMulLog (rσ i)) -
        (∑ i ∈ T', rσ i * ((CC i.1 : ℝ) + CC i.2)) ∧
      (∑ i ∈ T', rσ i * ((CC i.1 : ℝ) + CC i.2)) ≤
        (∑ i ∈ S', (p (join (i, σ)) / α σ) * ((CC i.1 : ℝ) + CC i.2)) := by
    intro σ hσ
    have hαp := hα_pos σ hσ
    exact ih n' hn'_lt G' a' b' c' d' ha'b' ha'c' ha'd' hb'c' hb'd' hc'd'
      (fun i => p (join (i, σ)) / α σ)
      (fun i hi => div_pos (hp _ (hjoin_S (i, σ) (mem_product.mpr ⟨hi, hσ⟩))) hαp)
      (by rw [← sum_div, div_self hαp.ne'])
  let rσ : E × E → E' × E' → ℝ := fun σ =>
    if hσ : σ ∈ Out then (hchild σ hσ).choose else fun _ => 0
  have hrσ_spec : ∀ σ (hσ : σ ∈ Out),
      (∀ i ∈ T', 0 ≤ rσ σ i) ∧ (∑ i ∈ T', rσ σ i) = 1 ∧
      (∀ (w' : Sym2 (Fin n') → ℝ),
        ∑ i ∈ S', (p (join (i, σ)) / α σ) * ((∑ e ∈ i.1, w' e) + ∑ e ∈ i.2, w' e) =
        ∑ i ∈ T', rσ σ i * ((∑ e ∈ i.1, w' e) + ∑ e ∈ i.2, w' e)) ∧
      (∑ i ∈ S', negMulLog (p (join (i, σ)) / α σ)) -
        (∑ i ∈ S', (p (join (i, σ)) / α σ) * ((CC i.1 : ℝ) + CC i.2)) ≤
      (∑ i ∈ T', negMulLog (rσ σ i)) -
        (∑ i ∈ T', rσ σ i * ((CC i.1 : ℝ) + CC i.2)) ∧
      (∑ i ∈ T', rσ σ i * ((CC i.1 : ℝ) + CC i.2)) ≤
        (∑ i ∈ S', (p (join (i, σ)) / α σ) * ((CC i.1 : ℝ) + CC i.2)) := by
    intro σ hσ; simpa only [rσ, dif_pos hσ] using (hchild σ hσ).choose_spec
  let r : E × E → ℝ := fun z =>
    if h : ∃ x ∈ T' ×ˢ Out, join x = z then α h.choose.2 * rσ h.choose.2 h.choose.1 else 0
  have hr_join : ∀ i ∈ T', ∀ σ ∈ Out, r (join (i, σ)) = α σ * rσ σ i := by
    intro i hi σ hσ
    have hex : ∃ x ∈ T' ×ˢ Out, join x = join (i, σ) := ⟨(i, σ), mem_product.mpr ⟨hi, hσ⟩, rfl⟩
    simp only [r, dif_pos hex]
    have hspec := hex.choose_spec
    have hx_eq : hex.choose = (i, σ) := by
      obtain ⟨h1, hs1⟩ := mem_product.mp hspec.1
      exact hjoin_inj
        (mem_MF.mp (mem_product.mp h1).1).1 (mem_MF.mp (mem_product.mp h1).2).1
        (mem_powerset.mp (mem_product.mp hs1).1) (mem_powerset.mp (mem_product.mp hs1).2)
        (mem_MF.mp (mem_product.mp hi).1).1 (mem_MF.mp (mem_product.mp hi).2).1
        (mem_powerset.mp (mem_product.mp hσ).1) (mem_powerset.mp (mem_product.mp hσ).2) hspec.2
    rw [hx_eq]
  have hP_S : ∑ z ∈ S, negMulLog (p z) =
      ∑ σ ∈ Out, (α σ * (∑ i ∈ S', negMulLog (p (join (i, σ)) / α σ)) + negMulLog (α σ)) := by
    rw [hsum_S_bij]
    refine sum_congr rfl fun σ hσ => ?_
    have hαp := hα_pos σ hσ
    have hterm : ∀ i ∈ S', negMulLog (p (join (i, σ))) =
        α σ * negMulLog (p (join (i, σ)) / α σ) + (p (join (i, σ)) / α σ) * negMulLog (α σ) := by
      intro i hi
      have hpos := hp _ (hjoin_S (i, σ) (mem_product.mpr ⟨hi, hσ⟩))
      have := negMulLog_mul hαp (div_nonneg hpos.le hαp.le)
      rwa [mul_div_cancel₀ _ hαp.ne'] at this
    rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, ← sum_mul, ← sum_div, div_self hαp.ne', one_mul]
  have hP_T : ∑ z ∈ T, negMulLog (r z) =
      ∑ σ ∈ Out, (α σ * (∑ i ∈ T', negMulLog (rσ σ i)) + negMulLog (α σ)) := by
    rw [hsum_T_bij]
    refine sum_congr rfl fun σ hσ => ?_
    have hαp := hα_pos σ hσ
    obtain ⟨hrnn, hrsum, _, _, _⟩ := hrσ_spec σ hσ
    have hterm : ∀ i ∈ T', negMulLog (r (join (i, σ))) =
        α σ * negMulLog (rσ σ i) + rσ σ i * negMulLog (α σ) := fun i hi => by
      rw [hr_join i hi σ hσ]
      exact negMulLog_mul hαp (hrnn i hi)
    rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, ← sum_mul, hrsum, one_mul]
  have hC_S : ∑ z ∈ S, p z * K z =
      ∑ σ ∈ Out, (α σ * (∑ i ∈ S', (p (join (i, σ)) / α σ) * ((CC i.1 : ℝ) + CC i.2)) +
        α σ * ((CC σ.1 : ℝ) + CC σ.2 - 2 * (n' : ℝ))) := by
    rw [hsum_S_bij]
    refine sum_congr rfl fun σ hσ => ?_
    have hαp := hα_pos σ hσ
    have hterm : ∀ i ∈ S', p (join (i, σ)) * K (join (i, σ)) =
        α σ * ((p (join (i, σ)) / α σ) * ((CC i.1 : ℝ) + CC i.2)) +
        p (join (i, σ)) * ((CC σ.1 : ℝ) + CC σ.2 - 2 * (n' : ℝ)) := by
      intro i hi
      rw [hjoin_K i σ
        (mem_MF.mp (mem_product.mp hi).1).1 (mem_MF.mp (mem_product.mp hi).2).1
        (mem_powerset.mp (mem_product.mp hσ).1) (mem_powerset.mp (mem_product.mp hσ).2)]
      field_simp [hαp.ne']
    rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, ← sum_mul]
  have hC_T : ∑ z ∈ T, r z * K z =
      ∑ σ ∈ Out, (α σ * (∑ i ∈ T', rσ σ i * ((CC i.1 : ℝ) + CC i.2)) +
        α σ * ((CC σ.1 : ℝ) + CC σ.2 - 2 * (n' : ℝ))) := by
    rw [hsum_T_bij]
    refine sum_congr rfl fun σ hσ => ?_
    obtain ⟨_, hrsum, _, _, _⟩ := hrσ_spec σ hσ
    have hterm : ∀ i ∈ T', r (join (i, σ)) * K (join (i, σ)) =
        α σ * (rσ σ i * ((CC i.1 : ℝ) + CC i.2)) +
        α σ * (rσ σ i * ((CC σ.1 : ℝ) + CC σ.2 - 2 * (n' : ℝ))) := by
      intro i hi
      rw [hr_join i hi σ hσ, hjoin_K i σ
        (mem_MF.mp (mem_product.mp hi).1).1 (mem_MF.mp (mem_product.mp hi).2).1
        (mem_powerset.mp (mem_product.mp hσ).1) (mem_powerset.mp (mem_product.mp hσ).2)]
      ring
    rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul, hrsum, one_mul]
  refine ⟨r, ?_, ?_, ?_, ?_, ?_⟩
  · intro z _
    by_cases h : ∃ x ∈ T' ×ˢ Out, join x = z
    · simp only [r, dif_pos h]
      obtain ⟨hi, hσ⟩ := mem_product.mp h.choose_spec.1
      exact mul_nonneg (hα_pos _ hσ).le ((hrσ_spec _ hσ).1 _ hi)
    · simp only [r, dif_neg h]; exact le_refl 0
  · change ∑ z ∈ T, r z = 1
    rw [hsum_T_bij]
    have : ∀ σ ∈ Out, ∑ i ∈ T', r (join (i, σ)) = α σ := fun σ hσ => by
      rw [sum_congr rfl fun i hi => hr_join i hi σ hσ, ← mul_sum, (hrσ_spec σ hσ).2.1, mul_one]
    rw [sum_congr rfl this]; exact hα_sum
  · intro w'
    let w'' : Sym2 (Fin n') → ℝ := fun e => w' (embV.sym2Map e)
    have hL_join : ∀ (i : E' × E') (σ : E × E),
        i.1 ⊆ G'.edgeFinset → i.2 ⊆ G'.edgeFinset → σ.1 ⊆ E_out → σ.2 ⊆ E_out →
        L w' (join (i, σ)) = ((∑ e ∈ i.1, w'' e) + ∑ e ∈ i.2, w'' e) + L w' σ := by
      intro i σ h1 h2 hs1 hs2
      dsimp only [L, join, w'']
      rw [sum_union (hdisj_img i.1 σ.1 h1 hs1), sum_union (hdisj_img i.2 σ.2 h2 hs2),
        sum_map, sum_map]
      ring
    change ∑ z ∈ S, p z * L w' z = ∑ z ∈ T, r z * L w' z
    rw [hsum_S_bij, hsum_T_bij]
    refine sum_congr rfl fun σ hσ => ?_
    have hαp := hα_pos σ hσ
    obtain ⟨_, hrsum, hLw, _, _⟩ := hrσ_spec σ hσ
    have hLHS : ∑ i ∈ S', p (join (i, σ)) * L w' (join (i, σ)) =
        α σ * (∑ i ∈ S', (p (join (i, σ)) / α σ) * ((∑ e ∈ i.1, w'' e) + ∑ e ∈ i.2, w'' e)) +
        α σ * L w' σ := by
      have hterm : ∀ i ∈ S', p (join (i, σ)) * L w' (join (i, σ)) =
          α σ * ((p (join (i, σ)) / α σ) * ((∑ e ∈ i.1, w'' e) + ∑ e ∈ i.2, w'' e)) +
          p (join (i, σ)) * L w' σ := by
        intro i hi
        rw [hL_join i σ
          (mem_MF.mp (mem_product.mp hi).1).1 (mem_MF.mp (mem_product.mp hi).2).1
          (mem_powerset.mp (mem_product.mp hσ).1) (mem_powerset.mp (mem_product.mp hσ).2)]
        field_simp [hαp.ne']
      rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, ← sum_mul]
    have hRHS : ∑ i ∈ T', r (join (i, σ)) * L w' (join (i, σ)) =
        α σ * (∑ i ∈ T', rσ σ i * ((∑ e ∈ i.1, w'' e) + ∑ e ∈ i.2, w'' e)) +
        α σ * L w' σ := by
      have hterm : ∀ i ∈ T', r (join (i, σ)) * L w' (join (i, σ)) =
          α σ * (rσ σ i * ((∑ e ∈ i.1, w'' e) + ∑ e ∈ i.2, w'' e)) +
          α σ * (rσ σ i * L w' σ) := by
        intro i hi
        rw [hr_join i hi σ hσ, hL_join i σ
          (mem_MF.mp (mem_product.mp hi).1).1 (mem_MF.mp (mem_product.mp hi).2).1
          (mem_powerset.mp (mem_product.mp hσ).1) (mem_powerset.mp (mem_product.mp hσ).2)]
        ring
      rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul, hrsum, one_mul]
    rw [hLHS, hRHS, hLw w'']
  · change (∑ z ∈ S, negMulLog (p z)) - (∑ z ∈ S, p z * K z) ≤
      (∑ z ∈ T, negMulLog (r z)) - (∑ z ∈ T, r z * K z)
    rw [hP_S, hC_S, hP_T, hC_T, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_le_sum fun σ hσ => ?_
    have hαp := (hα_pos σ hσ).le
    have hFσ := (hrσ_spec σ hσ).2.2.2.1
    nlinarith
  · change ∑ z ∈ T, r z * K z ≤ ∑ z ∈ S, p z * K z
    rw [hC_T, hC_S]
    refine sum_le_sum fun σ hσ => ?_
    have hαp := (hα_pos σ hσ).le
    have hCσ := (hrσ_spec σ hσ).2.2.2.2
    nlinarith

/-- Permutation sending four distinct vertices `(a, b, c, d)` to `(0, 1, 2, 3)`. -/
private lemma exists_perm_quad {n : ℕ} (hn : 4 ≤ n) (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ σ : Fin n ≃ Fin n,
      σ a = ⟨0, by omega⟩ ∧ σ b = ⟨1, by omega⟩ ∧ σ c = ⟨2, by omega⟩ ∧ σ d = ⟨3, by omega⟩ := by
  let x0 : Fin n := ⟨0, by omega⟩
  let x1 : Fin n := ⟨1, by omega⟩
  let x2 : Fin n := ⟨2, by omega⟩
  let x3 : Fin n := ⟨3, by omega⟩
  have h01 : x0 ≠ x1 := by simp [x0, x1, Fin.ext_iff]
  have h02 : x0 ≠ x2 := by simp [x0, x2, Fin.ext_iff]
  have h03 : x0 ≠ x3 := by simp [x0, x3, Fin.ext_iff]
  have h12 : x1 ≠ x2 := by simp [x1, x2, Fin.ext_iff]
  have h13 : x1 ≠ x3 := by simp [x1, x3, Fin.ext_iff]
  have h23 : x2 ≠ x3 := by simp [x2, x3, Fin.ext_iff]
  let σ1 : Fin n ≃ Fin n := Equiv.swap a x0
  have h1a : σ1 a = x0 := Equiv.swap_apply_left a x0
  have h1b : σ1 b ≠ x0 := fun h => hab (σ1.injective (h1a.trans h.symm))
  have h1c : σ1 c ≠ x0 := fun h => hac (σ1.injective (h1a.trans h.symm))
  have h1d : σ1 d ≠ x0 := fun h => had (σ1.injective (h1a.trans h.symm))
  have h1bc : σ1 b ≠ σ1 c := fun h => hbc (σ1.injective h)
  have h1bd : σ1 b ≠ σ1 d := fun h => hbd (σ1.injective h)
  have h1cd : σ1 c ≠ σ1 d := fun h => hcd (σ1.injective h)
  let σ2 : Fin n ≃ Fin n := Equiv.swap (σ1 b) x1
  have h20 : σ2 x0 = x0 := Equiv.swap_apply_of_ne_of_ne h1b.symm h01
  have h2b : σ2 (σ1 b) = x1 := Equiv.swap_apply_left _ _
  have h2c0 : σ2 (σ1 c) ≠ x0 := fun h => h1c (σ2.injective (h.trans h20.symm))
  have h2c1 : σ2 (σ1 c) ≠ x1 := fun h => h1bc (σ2.injective (h2b.trans h.symm))
  have h2d0 : σ2 (σ1 d) ≠ x0 := fun h => h1d (σ2.injective (h.trans h20.symm))
  have h2d1 : σ2 (σ1 d) ≠ x1 := fun h => h1bd (σ2.injective (h2b.trans h.symm))
  have h2cd : σ2 (σ1 c) ≠ σ2 (σ1 d) := fun h => h1cd (σ2.injective h)
  let σ3 : Fin n ≃ Fin n := Equiv.swap (σ2 (σ1 c)) x2
  have h30 : σ3 x0 = x0 := Equiv.swap_apply_of_ne_of_ne h2c0.symm h02
  have h31 : σ3 x1 = x1 := Equiv.swap_apply_of_ne_of_ne h2c1.symm h12
  have h3c : σ3 (σ2 (σ1 c)) = x2 := Equiv.swap_apply_left _ _
  have h3d0 : σ3 (σ2 (σ1 d)) ≠ x0 := fun h => h2d0 (σ3.injective (h.trans h30.symm))
  have h3d1 : σ3 (σ2 (σ1 d)) ≠ x1 := fun h => h2d1 (σ3.injective (h.trans h31.symm))
  have h3d2 : σ3 (σ2 (σ1 d)) ≠ x2 := fun h => h2cd (σ3.injective (h3c.trans h.symm))
  let σ4 : Fin n ≃ Fin n := Equiv.swap (σ3 (σ2 (σ1 d))) x3
  have h40 : σ4 x0 = x0 := Equiv.swap_apply_of_ne_of_ne h3d0.symm h03
  have h41 : σ4 x1 = x1 := Equiv.swap_apply_of_ne_of_ne h3d1.symm h13
  have h42 : σ4 x2 = x2 := Equiv.swap_apply_of_ne_of_ne h3d2.symm h23
  have h4d : σ4 (σ3 (σ2 (σ1 d))) = x3 := Equiv.swap_apply_left _ _
  refine ⟨σ1.trans (σ2.trans (σ3.trans σ4)), ?_, ?_, ?_, ?_⟩
  · change σ4 (σ3 (σ2 (σ1 a))) = x0; rw [h1a, h20, h30, h40]
  · change σ4 (σ3 (σ2 (σ1 b))) = x1; rw [h2b, h31, h41]
  · change σ4 (σ3 (σ2 (σ1 c))) = x2; rw [h3c, h42]
  · change σ4 (σ3 (σ2 (σ1 d))) = x3; rw [h4d]

private lemma deg_comap_perm {n : ℕ} (G : SimpleGraph (Fin n)) (σ : Fin n ≃ Fin n) (v : Fin n) :
    ((SimpleGraph.comap σ.symm G).edgeFinset.filter fun e => σ v ∈ e).card =
      (G.edgeFinset.filter fun e => v ∈ e).card := by
  let emb : Sym2 (Fin n) ↪ Sym2 (Fin n) := σ.toEmbedding.sym2Map
  have hEq : (SimpleGraph.comap σ.symm G).edgeFinset.filter (fun e => σ v ∈ e) =
      (G.edgeFinset.filter fun e => v ∈ e).map emb := by
    ext e
    induction e using Sym2.ind with | _ x y =>
      simp only [mem_filter, SimpleGraph.mem_edgeFinset, mem_map]
      constructor
      · rintro ⟨hadj, hxy⟩
        have hadj' : G.Adj (σ.symm x) (σ.symm y) := hadj
        refine ⟨s(σ.symm x, σ.symm y), ⟨hadj', ?_⟩, ?_⟩
        · rcases Sym2.mem_iff.mp hxy with h | h
          · rw [Sym2.mem_iff]; left; exact (σ.symm_apply_eq.mpr h.symm).symm
          · rw [Sym2.mem_iff]; right; exact (σ.symm_apply_eq.mpr h.symm).symm
        · change s(σ (σ.symm x), σ (σ.symm y)) = s(x, y); simp
      · rintro ⟨s, ⟨hadj, hs⟩, hse⟩
        induction s using Sym2.ind with | _ p r =>
          change s(σ p, σ r) = s(x, y) at hse
          have hs' : v = p ∨ v = r := Sym2.mem_iff.mp hs
          rcases Sym2.eq_iff.mp hse with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨by change G.Adj (σ.symm (σ p)) (σ.symm (σ r)); simpa using hadj, ?_⟩
            rw [Sym2.mem_iff]; rcases hs' with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl
          · refine ⟨by change G.Adj (σ.symm (σ r)) (σ.symm (σ p)); simpa using hadj.symm, ?_⟩
            rw [Sym2.mem_iff]; rcases hs' with rfl | rfl; exact Or.inr rfl; exact Or.inl rfl
  rw [hEq, card_map]

/-- Unmarked vertex with no 1-vertex separator from `{a, b, c, d}` has degree ≥ 2. -/
private lemma deg_ge_two_of_no_dangling {n : ℕ} (G : SimpleGraph (Fin n)) (a b c d v : Fin n)
    (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c) (hvd : v ≠ d)
    (hnd : ∀ w : Fin n, w ≠ v → ∃ t : Fin n,
      (t = a ∨ t = b ∨ t = c ∨ t = d) ∧ ∃ γ : G.Walk v t, w ∉ γ.support) :
    2 ≤ (G.edgeFinset.filter fun e => v ∈ e).card := by
  obtain ⟨t₁, ht₁, γ₁, _⟩ := hnd a hva.symm
  cases γ₁ with
  | nil =>
    rcases ht₁ with rfl | rfl | rfl | rfl <;> contradiction
  | @cons _ u₁ _ hvu₁ _ =>
    obtain ⟨t₂, ht₂, γ₂, hnu₁⟩ := hnd u₁ hvu₁.ne.symm
    cases γ₂ with
    | nil => rcases ht₂ with rfl | rfl | rfl | rfl <;> contradiction
    | @cons _ u₂ _ hvu₂ _ =>
      have hu12 : u₁ ≠ u₂ := fun h => hnu₁ (by subst h; simp)
      have hne : s(v, u₁) ≠ s(v, u₂) := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, h2⟩
        · exact hu12 h
        · exact hu12 (h2.trans h1)
      have hsub : ({s(v, u₁), s(v, u₂)} : Finset (Sym2 (Fin n))) ⊆ G.edgeFinset.filter fun e => v ∈ e := by
        intro e he
        simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl
        · exact mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hvu₁, Sym2.mem_mk_left v u₁⟩
        · exact mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hvu₂, Sym2.mem_mk_left v u₂⟩
      have hc := card_le_card hsub
      rwa [card_pair hne] at hc

private lemma transfer_swap_ab {n : ℕ} (G : SimpleGraph (Fin n)) (a b c d : Fin n) :
    ColdProp G b a c d → ColdProp G a b c d := by
  intro h
  have h1 : MF G (fun A => CE a b A ∧ ¬ CE c d A) = MF G (fun A => CE b a A ∧ ¬ CE c d A) :=
    MF_congr fun _ => by simp only [ce_symm_iff (u := a) (v := b)]
  have h2 : MF G (fun A => CE c d A ∧ ¬ CE a b A) = MF G (fun A => CE c d A ∧ ¬ CE b a A) :=
    MF_congr fun _ => by simp only [ce_symm_iff (u := a) (v := b)]
  have h3 : MF G (fun A => CE a b A ∧ CE c d A) = MF G (fun A => CE b a A ∧ CE c d A) :=
    MF_congr fun _ => by simp only [ce_symm_iff (u := a) (v := b)]
  have h4 : MF G (fun A => ¬ CE a b A ∧ ¬ CE c d A) = MF G (fun A => ¬ CE b a A ∧ ¬ CE c d A) :=
    MF_congr fun _ => by simp only [ce_symm_iff (u := a) (v := b)]
  unfold ColdProp at h ⊢
  dsimp only at h ⊢
  rw [h1, h2, h3, h4]
  exact h

private lemma transfer_swap_cd {n : ℕ} (G : SimpleGraph (Fin n)) (a b c d : Fin n) :
    ColdProp G a b d c → ColdProp G a b c d := by
  intro h
  have h1 : MF G (fun A => CE a b A ∧ ¬ CE c d A) = MF G (fun A => CE a b A ∧ ¬ CE d c A) :=
    MF_congr fun _ => by simp only [ce_symm_iff (u := c) (v := d)]
  have h2 : MF G (fun A => CE c d A ∧ ¬ CE a b A) = MF G (fun A => CE d c A ∧ ¬ CE a b A) :=
    MF_congr fun _ => by simp only [ce_symm_iff (u := c) (v := d)]
  have h3 : MF G (fun A => CE a b A ∧ CE c d A) = MF G (fun A => CE a b A ∧ CE d c A) :=
    MF_congr fun _ => by simp only [ce_symm_iff (u := c) (v := d)]
  have h4 : MF G (fun A => ¬ CE a b A ∧ ¬ CE c d A) = MF G (fun A => ¬ CE a b A ∧ ¬ CE d c A) :=
    MF_congr fun _ => by simp only [ce_symm_iff (u := c) (v := d)]
  unfold ColdProp at h ⊢
  dsimp only at h ⊢
  rw [h1, h2, h3, h4]
  exact h

private lemma transfer_swap_pairs {n : ℕ} (G : SimpleGraph (Fin n)) (a b c d : Fin n) :
    ColdProp G c d a b → ColdProp G a b c d := by
  intro hcd p hp hp1
  let E := Finset (Sym2 (Fin n))
  let S1 := MF G (fun A => CE a b A ∧ ¬ CE c d A) ×ˢ MF G (fun A => CE c d A ∧ ¬ CE a b A)
  let S2 := MF G (fun A => CE c d A ∧ ¬ CE a b A) ×ˢ MF G (fun A => CE a b A ∧ ¬ CE c d A)
  let T1 := MF G (fun A => CE a b A ∧ CE c d A) ×ˢ MF G (fun A => ¬ CE a b A ∧ ¬ CE c d A)
  let T2 := MF G (fun A => CE c d A ∧ CE a b A) ×ˢ MF G (fun A => ¬ CE c d A ∧ ¬ CE a b A)
  have hT_eq : T2 = T1 := by
    have h1 : MF G (fun A => CE c d A ∧ CE a b A) = MF G (fun A => CE a b A ∧ CE c d A) :=
      MF_congr fun _ => and_comm
    have h2 : MF G (fun A => ¬ CE c d A ∧ ¬ CE a b A) = MF G (fun A => ¬ CE a b A ∧ ¬ CE c d A) :=
      MF_congr fun _ => and_comm
    simp only [T1, T2, h1, h2]
  have hsumS : ∀ f : E × E → ℝ, ∑ i ∈ S2, f i = ∑ i ∈ S1, f i.swap := fun f =>
    (sum_bij (fun i _ => i.swap)
      (fun i hi => by obtain ⟨h1, h2⟩ := mem_product.mp hi; exact mem_product.mpr ⟨h2, h1⟩)
      (fun i₁ _ i₂ _ h => Prod.swap_injective h)
      (fun j hj => ⟨j.swap, by obtain ⟨h1, h2⟩ := mem_product.mp hj; exact mem_product.mpr ⟨h2, h1⟩, Prod.swap_swap j⟩)
      (fun _ _ => rfl)).symm
  let p' : E × E → ℝ := fun i => p i.swap
  have hp' : ∀ i ∈ S2, 0 < p' i := fun i hi =>
    hp i.swap (by obtain ⟨h1, h2⟩ := mem_product.mp hi; exact mem_product.mpr ⟨h2, h1⟩)
  have hp'1 : ∑ i ∈ S2, p' i = 1 := by rw [hsumS]; simp only [p', Prod.swap_swap]; exact hp1
  obtain ⟨r, hr, hr1, hL, hF, hP⟩ := hcd p' hp' hp'1
  change ∀ i ∈ T2, 0 ≤ r i at hr
  change ∑ i ∈ T2, r i = 1 at hr1
  rw [hT_eq] at hr hr1
  refine ⟨r, hr, hr1, ?_, ?_, ?_⟩
  · intro w
    have hEq := hL w
    change ∑ i ∈ S2, p' i * ((∑ e ∈ i.1, w e) + ∑ e ∈ i.2, w e) =
      ∑ i ∈ T2, r i * ((∑ e ∈ i.1, w e) + ∑ e ∈ i.2, w e) at hEq
    rw [hT_eq, hsumS] at hEq
    have hcomm : ∀ i : E × E, p' i.swap * ((∑ e ∈ i.swap.1, w e) + ∑ e ∈ i.swap.2, w e) =
        p i * ((∑ e ∈ i.1, w e) + ∑ e ∈ i.2, w e) := fun i => by
      dsimp only [p', Prod.fst_swap, Prod.snd_swap]; rw [Prod.swap_swap]; ring
    simpa only [hcomm] using hEq
  · have hPeq : ∑ i ∈ S2, negMulLog (p' i) = ∑ i ∈ S1, negMulLog (p i) := by
      rw [hsumS]; simp only [p', Prod.swap_swap]
    have hCeq : ∑ i ∈ S2, p' i * ((CC i.1 : ℝ) + CC i.2) =
        ∑ i ∈ S1, p i * ((CC i.1 : ℝ) + CC i.2) := by
      rw [hsumS]; refine sum_congr rfl fun i _ => ?_
      dsimp only [p', Prod.fst_swap, Prod.snd_swap]; rw [Prod.swap_swap]; ring
    change (∑ i ∈ S2, negMulLog (p' i)) - (∑ i ∈ S2, p' i * ((CC i.1 : ℝ) + CC i.2)) ≤
      (∑ i ∈ T2, negMulLog (r i)) - (∑ i ∈ T2, r i * ((CC i.1 : ℝ) + CC i.2)) at hF
    rw [hT_eq] at hF
    change (∑ i ∈ S1, negMulLog (p i)) - (∑ i ∈ S1, p i * ((CC i.1 : ℝ) + CC i.2)) ≤
      (∑ i ∈ T1, negMulLog (r i)) - (∑ i ∈ T1, r i * ((CC i.1 : ℝ) + CC i.2))
    linarith
  · have hCeq : ∑ i ∈ S2, p' i * ((CC i.1 : ℝ) + CC i.2) =
        ∑ i ∈ S1, p i * ((CC i.1 : ℝ) + CC i.2) := by
      rw [hsumS]; refine sum_congr rfl fun i _ => ?_
      dsimp only [p', Prod.fst_swap, Prod.snd_swap]; rw [Prod.swap_swap]; ring
    change ∑ i ∈ T2, r i * ((CC i.1 : ℝ) + CC i.2) ≤ ∑ i ∈ S2, p' i * ((CC i.1 : ℝ) + CC i.2) at hP
    rw [hT_eq] at hP
    change ∑ i ∈ T1, r i * ((CC i.1 : ℝ) + CC i.2) ≤ ∑ i ∈ S1, p i * ((CC i.1 : ℝ) + CC i.2)
    linarith

/-- Full strong-induction reduction for `R4.H2.R1.H2`. -/
private lemma main_core (hH1 : H1) (hH2 : H2) :
    _root_.OMA.R_random_cluster_connectivity_positive_correlation_R4_H2_R1.H2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G a b c d hab hac had hbc hbd hcd
    change ColdProp G a b c d
    -- Step 1: Check for a 0/1-vertex cut separating {a, b} from {c, d}
    by_cases hcut : ∃ w : Fin n, ∀ (s t : Fin n) (γ : G.Walk s t),
        (s = a ∨ s = b) → (t = c ∨ t = d) → w ∈ γ.support
    · obtain ⟨w, hw⟩ := hcut
      exact transfer_of_cut G a b c d w hw
    push Not at hcut
    -- Step 2: Check for an unmarked dangling 1-vertex block
    by_cases hdang : ∃ (v₀ : Fin n), v₀ ≠ a ∧ v₀ ≠ b ∧ v₀ ≠ c ∧ v₀ ≠ d ∧
        ∃ w : Fin n, w ≠ v₀ ∧ ∀ t : Fin n, (t = a ∨ t = b ∨ t = c ∨ t = d) →
          ∀ γ : G.Walk v₀ t, w ∈ γ.support
    · obtain ⟨v₀, hva, hvb, hvc, hvd, w, hwv, hsep⟩ := hdang
      exact transfer_of_dangling G a b c d v₀ w hva hvb hvc hvd hwv hsep
        (fun n' hn' G' a' b' c' d' h1 h2 h3 h4 h5 h6 => ih n' hn' G' a' b' c' d' h1 h2 h3 h4 h5 h6)
        hab hac had hbc hbd hcd
    push Not at hdang
    -- Step 3: Now 4 ≤ n
    have hn4 : 4 ≤ n := by
      have hcard : ({a, b, c, d} : Finset (Fin n)).card = 4 := by
        rw [card_insert_of_notMem (by simp [hab, hac, had]),
            card_insert_of_notMem (by simp [hbc, hbd]), card_pair hcd]
      have hle := card_le_card (subset_univ ({a, b, c, d} : Finset (Fin n)))
      simpa [hcard, Fintype.card_fin] using hle
    -- Step 4: Normalize terminals via D_4 symmetry so deg a ≤ deg b, deg c ≤ deg d, deg a ≤ deg c
    suffices hnorm : ∀ (a' b' c' d' : Fin n),
        a' ≠ b' → a' ≠ c' → a' ≠ d' → b' ≠ c' → b' ≠ d' → c' ≠ d' →
        (∀ w : Fin n, ∃ (s t : Fin n) (γ : G.Walk s t),
          (s = a' ∨ s = b') ∧ (t = c' ∨ t = d') ∧ w ∉ γ.support) →
        (∀ v : Fin n, v ≠ a' → v ≠ b' → v ≠ c' → v ≠ d' →
          ∀ w : Fin n, w ≠ v → ∃ t : Fin n,
            (t = a' ∨ t = b' ∨ t = c' ∨ t = d') ∧ ∃ γ : G.Walk v t, w ∉ γ.support) →
        (G.edgeFinset.filter fun e => a' ∈ e).card ≤ (G.edgeFinset.filter fun e => b' ∈ e).card →
        (G.edgeFinset.filter fun e => c' ∈ e).card ≤ (G.edgeFinset.filter fun e => d' ∈ e).card →
        (G.edgeFinset.filter fun e => a' ∈ e).card ≤ (G.edgeFinset.filter fun e => c' ∈ e).card →
        ColdProp G a' b' c' d' by
      have hpair_norm : ∀ (a₁ b₁ c₁ d₁ : Fin n),
          a₁ ≠ b₁ → a₁ ≠ c₁ → a₁ ≠ d₁ → b₁ ≠ c₁ → b₁ ≠ d₁ → c₁ ≠ d₁ →
          (∀ w : Fin n, ∃ (s t : Fin n) (γ : G.Walk s t),
            (s = a₁ ∨ s = b₁) ∧ (t = c₁ ∨ t = d₁) ∧ w ∉ γ.support) →
          (∀ v : Fin n, v ≠ a₁ → v ≠ b₁ → v ≠ c₁ → v ≠ d₁ →
            ∀ w : Fin n, w ≠ v → ∃ t : Fin n,
              (t = a₁ ∨ t = b₁ ∨ t = c₁ ∨ t = d₁) ∧ ∃ γ : G.Walk v t, w ∉ γ.support) →
          (G.edgeFinset.filter fun e => a₁ ∈ e).card ≤ (G.edgeFinset.filter fun e => b₁ ∈ e).card →
          (G.edgeFinset.filter fun e => c₁ ∈ e).card ≤ (G.edgeFinset.filter fun e => d₁ ∈ e).card →
          ColdProp G a₁ b₁ c₁ d₁ := by
        intro a₁ b₁ c₁ d₁ h1 h2 h3 h4 h5 h6 hc1 hd1 hda hdc
        by_cases hacd : (G.edgeFinset.filter fun e => a₁ ∈ e).card ≤ (G.edgeFinset.filter fun e => c₁ ∈ e).card
        · exact hnorm a₁ b₁ c₁ d₁ h1 h2 h3 h4 h5 h6 hc1 hd1 hda hdc hacd
        · refine transfer_swap_pairs G a₁ b₁ c₁ d₁
            (hnorm c₁ d₁ a₁ b₁ h6 h2.symm h4.symm h3.symm h5.symm h1 ?_ ?_ hdc hda (by omega))
          · intro w
            obtain ⟨s, t, γ, hs, ht, hnw⟩ := hc1 w
            exact ⟨t, s, γ.reverse, ht, hs, by simpa [SimpleGraph.Walk.support_reverse] using hnw⟩
          · intro v hvc hvd hva hvb w hwv
            obtain ⟨t, ht, γ, hnw⟩ := hd1 v hva hvb hvc hvd w hwv
            exact ⟨t, by tauto, γ, hnw⟩
      have hab_norm : ∀ (a₁ b₁ c₁ d₁ : Fin n),
          a₁ ≠ b₁ → a₁ ≠ c₁ → a₁ ≠ d₁ → b₁ ≠ c₁ → b₁ ≠ d₁ → c₁ ≠ d₁ →
          (∀ w : Fin n, ∃ (s t : Fin n) (γ : G.Walk s t),
            (s = a₁ ∨ s = b₁) ∧ (t = c₁ ∨ t = d₁) ∧ w ∉ γ.support) →
          (∀ v : Fin n, v ≠ a₁ → v ≠ b₁ → v ≠ c₁ → v ≠ d₁ →
            ∀ w : Fin n, w ≠ v → ∃ t : Fin n,
              (t = a₁ ∨ t = b₁ ∨ t = c₁ ∨ t = d₁) ∧ ∃ γ : G.Walk v t, w ∉ γ.support) →
          (G.edgeFinset.filter fun e => a₁ ∈ e).card ≤ (G.edgeFinset.filter fun e => b₁ ∈ e).card →
          ColdProp G a₁ b₁ c₁ d₁ := by
        intro a₁ b₁ c₁ d₁ h1 h2 h3 h4 h5 h6 hc1 hd1 hda
        by_cases hdc : (G.edgeFinset.filter fun e => c₁ ∈ e).card ≤ (G.edgeFinset.filter fun e => d₁ ∈ e).card
        · exact hpair_norm a₁ b₁ c₁ d₁ h1 h2 h3 h4 h5 h6 hc1 hd1 hda hdc
        · exact transfer_swap_cd G a₁ b₁ c₁ d₁ (hpair_norm a₁ b₁ d₁ c₁ h1 h3 h2 h5 h4 h6.symm
            (fun w => by obtain ⟨s, t, γ, hs, ht, hnw⟩ := hc1 w; exact ⟨s, t, γ, hs, ht.symm, hnw⟩)
            (fun v hva hvb hvd hvc w hwv => by
              obtain ⟨t, ht, γ, hnw⟩ := hd1 v hva hvb hvc hvd w hwv; exact ⟨t, by tauto, γ, hnw⟩)
            hda (by omega))
      by_cases hda : (G.edgeFinset.filter fun e => a ∈ e).card ≤ (G.edgeFinset.filter fun e => b ∈ e).card
      · exact hab_norm a b c d hab hac had hbc hbd hcd hcut hdang hda
      · exact transfer_swap_ab G a b c d (hab_norm b a c d hab.symm hbc hbd hac had hcd
          (fun w => by obtain ⟨s, t, γ, hs, ht, hnw⟩ := hcut w; exact ⟨s, t, γ, hs.symm, ht, hnw⟩)
          (fun v hvb hva hvc hvd w hwv => by
            obtain ⟨t, ht, γ, hnw⟩ := hdang v hva hvb hvc hvd w hwv; exact ⟨t, by tauto, γ, hnw⟩)
          (by omega))
    intro a' b' c' d' hab' hac' had' hbc' hbd' hcd' hcut' hdang' hda_b hdc_d hda_c
    -- Step 5: Permute (a', b', c', d') to (0, 1, 2, 3)!
    obtain ⟨σ, hσa, hσb, hσc, hσd⟩ := exists_perm_quad hn4 a' b' c' d' hab' hac' had' hbc' hbd' hcd'
    refine transfer_map_perm G a' b' c' d' σ ?_
    let G' : SimpleGraph (Fin n) := SimpleGraph.comap σ.symm G
    let a0 : Fin n := ⟨0, by omega⟩
    let b0 : Fin n := ⟨1, by omega⟩
    let c0 : Fin n := ⟨2, by omega⟩
    let d0 : Fin n := ⟨3, by omega⟩
    change σ a' = a0 at hσa; change σ b' = b0 at hσb; change σ c' = c0 at hσc; change σ d' = d0 at hσd
    rw [hσa, hσb, hσc, hσd]
    intro p hp hp1
    let S := MF G' (fun A => CE a0 b0 A ∧ ¬ CE c0 d0 A) ×ˢ MF G' (fun A => CE c0 d0 A ∧ ¬ CE a0 b0 A)
    have hSne : S.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have h0 : ∑ i ∈ S, p i = 0 := by rw [hne]; simp
      have hp1' : ∑ i ∈ S, p i = 1 := hp1
      linarith
    obtain ⟨⟨A0, B0⟩, hAB0⟩ := hSne
    have hA0 := mem_MF.mp (mem_product.mp hAB0).1
    have hB0 := mem_MF.mp (mem_product.mp hAB0).2
    have hr_ab : G'.Reachable a0 b0 := ce_implies_graph_reach hA0.1 hA0.2.1
    have hr_cd : G'.Reachable c0 d0 := ce_implies_graph_reach hB0.1 hB0.2.1
    let iso : G ≃g G' :=
      { toEquiv := σ
        map_rel_iff' := by intro u v; simp [G', SimpleGraph.comap_adj] }
    have hcut0 : ∀ w : Fin n, ∃ (s t : Fin n) (γ : G'.Walk s t),
        (s = a0 ∨ s = b0) ∧ (t = c0 ∨ t = d0) ∧ w ∉ γ.support := by
      intro w
      obtain ⟨s, t, γ, hs, ht, hnw⟩ := hcut' (σ.symm w)
      refine ⟨σ s, σ t, γ.map iso.toHom, ?_, ?_, ?_⟩
      · rcases hs with rfl | rfl; exact Or.inl hσa; exact Or.inr hσb
      · rcases ht with rfl | rfl; exact Or.inl hσc; exact Or.inr hσd
      · rw [SimpleGraph.Walk.support_map, List.mem_map]
        rintro ⟨z, hz, hzw⟩
        exact hnw (by have : z = σ.symm w := σ.injective (by simpa [iso] using hzw); exact this ▸ hz)
    have hdang0 : ∀ v : Fin n, v ≠ a0 → v ≠ b0 → v ≠ c0 → v ≠ d0 →
        ∀ w : Fin n, w ≠ v → ∃ t : Fin n,
          (t = a0 ∨ t = b0 ∨ t = c0 ∨ t = d0) ∧ ∃ γ : G'.Walk v t, w ∉ γ.support := by
      intro v hva hvb hvc hvd w hwv
      have hva' : σ.symm v ≠ a' := fun h => hva (by rw [← hσa, ← h, σ.apply_symm_apply])
      have hvb' : σ.symm v ≠ b' := fun h => hvb (by rw [← hσb, ← h, σ.apply_symm_apply])
      have hvc' : σ.symm v ≠ c' := fun h => hvc (by rw [← hσc, ← h, σ.apply_symm_apply])
      have hvd' : σ.symm v ≠ d' := fun h => hvd (by rw [← hσd, ← h, σ.apply_symm_apply])
      obtain ⟨t, ht, γ, hnw⟩ := hdang' (σ.symm v) hva' hvb' hvc' hvd' (σ.symm w)
        (fun h => hwv (σ.symm.injective h))
      have hv_eq : σ (σ.symm v) = v := σ.apply_symm_apply v
      refine ⟨σ t, ?_, SimpleGraph.Walk.copy (γ.map iso.toHom) hv_eq rfl, ?_⟩
      · rcases ht with rfl | rfl | rfl | rfl
        · exact Or.inl hσa
        · exact Or.inr (Or.inl hσb)
        · exact Or.inr (Or.inr (Or.inl hσc))
        · exact Or.inr (Or.inr (Or.inr hσd))
      · rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map, List.mem_map]
        rintro ⟨z, hz, hzw⟩
        exact hnw (by have : z = σ.symm w := σ.injective (by simpa [iso] using hzw); exact this ▸ hz)
    have hconn0 : G'.Connected := by
      have : Nonempty (Fin n) := ⟨a0⟩
      refine SimpleGraph.Connected.mk fun x y => ?_
      have hreach_a0 : ∀ z : Fin n, G'.Reachable z a0 := by
        intro z
        obtain ⟨s, t, γst, hs, ht, _⟩ := hcut0 a0
        have hr_st : G'.Reachable s t := ⟨γst⟩
        have hr_ac : G'.Reachable a0 c0 := by
          have hrs : G'.Reachable a0 s := by rcases hs with rfl | rfl; exact .rfl; exact hr_ab
          have hrt : G'.Reachable t c0 := by rcases ht with rfl | rfl; exact .rfl; exact hr_cd.symm
          exact hrs.trans (hr_st.trans hrt)
        have hterm_a : ∀ t' : Fin n, (t' = a0 ∨ t' = b0 ∨ t' = c0 ∨ t' = d0) → G'.Reachable t' a0 := by
          rintro t' (rfl | rfl | rfl | rfl)
          · exact .rfl
          · exact hr_ab.symm
          · exact hr_ac.symm
          · exact hr_cd.symm.trans hr_ac.symm
        by_cases hz : z = a0 ∨ z = b0 ∨ z = c0 ∨ z = d0
        · exact hterm_a z hz
        · push Not at hz
          obtain ⟨t', ht', γ', _⟩ := hdang0 z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2 a0 hz.1.symm
          exact SimpleGraph.Reachable.trans ⟨γ'⟩ (hterm_a t' ht')
      exact (hreach_a0 x).trans (hreach_a0 y).symm
    have hdeg2_0 : ∀ v : Fin n, v ≠ a0 → v ≠ b0 → v ≠ c0 → v ≠ d0 →
        2 ≤ (G'.edgeFinset.filter fun e => v ∈ e).card := fun v hva hvb hvc hvd =>
      deg_ge_two_of_no_dangling G' a0 b0 c0 d0 v hva hvb hvc hvd (hdang0 v hva hvb hvc hvd)
    have hda_b0 : (G'.edgeFinset.filter fun e => a0 ∈ e).card ≤ (G'.edgeFinset.filter fun e => b0 ∈ e).card := by
      rw [← hσa, ← hσb, deg_comap_perm, deg_comap_perm]; exact hda_b
    have hdc_d0 : (G'.edgeFinset.filter fun e => c0 ∈ e).card ≤ (G'.edgeFinset.filter fun e => d0 ∈ e).card := by
      rw [← hσc, ← hσd, deg_comap_perm, deg_comap_perm]; exact hdc_d
    have hda_c0 : (G'.edgeFinset.filter fun e => a0 ∈ e).card ≤ (G'.edgeFinset.filter fun e => c0 ∈ e).card := by
      rw [← hσa, ← hσc, deg_comap_perm, deg_comap_perm]; exact hda_c
    by_cases hdir : G'.Adj a0 b0 ∨ G'.Adj c0 d0
    · exact hH1 n hn4 G' hconn0 hcut0 hdang0 hdeg2_0 hda_b0 hdc_d0 hda_c0 hdir p hp hp1
    · push Not at hdir
      exact hH2 n hn4 G' hconn0 hcut0 hdang0 hdeg2_0 hda_b0 hdc_d0 hda_c0 hdir p hp hp1

end
end Helpers

theorem main :
    H1 → H2 → OMA.R_random_cluster_connectivity_positive_correlation_R4_H2_R1.H2 :=
  main_core

end OMA.R_random_cluster_connectivity_positive_correlation_R4_H2_R1_H2_R1
