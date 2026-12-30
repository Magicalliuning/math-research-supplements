import OMAReductions.R_random_cluster_connectivity_positive_correlation_R2_H2_R1
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.NatCard

-- Reduction random-cluster-connectivity-positive-correlation.R2.H2.R1.H1.R1 of random-cluster-connectivity-positive-correlation.R2.H2.R1.H1
-- Credit: @Magicalliuning.
-- Parent lower-moment reduction R2.H2.R1 (#404236) and R2 (#351913).

/-!
Strengthens and splits the connected 3-terminal lower-moment core (`R2.H2.R1.H1`):
1. **Unconditional elimination of `s(b, d) ∈ H`**: whenever `s(b, d) ∈ H`, for every
   `R ⊆ H` either `s(b, d) ∈ R` (forcing `x R = y R`) or `s(b, d) ∈ H \ R` (forcing
   `x B = y B`); in both cases `(x R - x B) * (y R - y B) ≥ 0` pointwise, so the
   entire correlation sum is nonnegative. Thus `{a, b, d}` is an independent set.
2. **Sharp degree-sum elimination**: from `deg(v) ≥ 2` on all vertices and `deg(v) ≥ 3`
   on all `n - 3` non-terminals, the handshake identity `∑ v, deg v = 2 * H.card`
   forces `3 * n - 3 ≤ 2 * H.card`, strictly tightening `H.card ≤ 3k + 1` to
   `H.card ≤ 3k` and `n ≤ 2k + 1` (eliminating the `H.card = 3k + 1` boundary).
3. **Canonical labeling & terminal symmetry**: transports `(a, b, d)` to `(0, 1, 2)`
   with `deg(1) ≤ deg(2)` by `b ↔ d` symmetry.
4. **Minimum-degree split**:
   - `H1`: canonical independent-terminal branch with a degree-2 terminal (`deg 0 = 2 ∨ deg 1 = 2`),
     `H.card ≤ 3k`, `n ≤ 2k + 1`.
   - `H2`: canonical independent-terminal cubic-or-denser core (`∀ v, deg v ≥ 3`),
     where the handshake identity further forces `3n ≤ 2 * H.card`, eliminating `k = 4`
     and three edge layers (`H.card + 3 ≤ 3k`, `n + 2 ≤ 2k`, `4 < k`).
-/

namespace OMA.R_random_cluster_connectivity_positive_correlation_R2_H2_R1_H1_R1

open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE

/-- Canonical 3-terminal lower-moment core with independent terminals `(0, 1, 2)`,
`H.card ≤ 3k`, `n ≤ 2k + 1`, `deg(1) ≤ deg(2)`, and a degree-2 terminal (`deg 0 = 2 ∨ deg 1 = 2`). -/
def H1 : Prop :=
  ∀ (n : ℕ) (hn : 7 ≤ n) (H : Finset (Sym2 (Fin n))),
      let a : Fin n := ⟨0, by omega⟩
      let b : Fin n := ⟨1, by omega⟩
      let d : Fin n := ⟨2, by omega⟩
      s(a, b) ∉ H → s(a, d) ∉ H → s(b, d) ∉ H →
      componentCount H = 1 →
      (∀ u v, s(u, v) ∈ H → u ≠ v ∧ connectivityEvent u v (H.erase s(u, v))) →
      (∀ v : Fin n, ∃ u w, u ≠ w ∧ s(v, u) ∈ H ∧ s(v, w) ∈ H) →
      (∀ v, v ≠ a → v ≠ b → v ≠ d →
        ∀ u w, u ≠ w → s(v, u) ∈ H → s(v, w) ∈ H →
        ∃ t, t ≠ u ∧ t ≠ w ∧ s(v, t) ∈ H) →
      (H.filter fun e => b ∈ e).card ≤ (H.filter fun e => d ∈ e).card →
      ((H.filter fun e => a ∈ e).card = 2 ∨ (H.filter fun e => b ∈ e).card = 2) →
      (∀ P ⊂ H, P.Nonempty → componentCount P + componentCount (H \ P) < n + 1) →
      (∀ P ⊂ H, 2 ≤ P.card → connectivityEvent a b (H \ P) → connectivityEvent a d (H \ P) →
        componentCount P + componentCount (H \ P) + 1 < n + 1) →
      H.card ≤ 3 * (H.card + 1 - n) →
      n ≤ 2 * (H.card + 1 - n) + 1 →
      (∃ f ∈ H, ∃ U ⊆ H, ¬ connectivityEvent a b U ∧ ¬ connectivityEvent a d U ∧
        connectivityEvent a b (insert f U) ∧ connectivityEvent a d (insert f U)) →
      3 < H.card + 1 - n →
      ∀ j : ℕ, 0 < j → j + 1 < H.card + 1 - n →
      j + 4 ≤ n →
      let x := fun A => if connectivityEvent a b A then (1 : ℤ) else 0
      let y := fun A => if connectivityEvent a d A then (1 : ℤ) else 0
      0 ≤ ∑ R ∈ H.powerset,
        let B := H \ R
        let L := n + 1 - (componentCount R + componentCount B)
        ((L - 1).choose j : ℤ) * ((x R - x B) * (y R - y B))

/-- Canonical 3-terminal lower-moment core with independent terminals `(0, 1, 2)` and
minimum degree `≥ 3` on EVERY vertex (forcing `4 < k`, `H.card + 3 ≤ 3k`, `n + 2 ≤ 2k`). -/
def H2 : Prop :=
  ∀ (n : ℕ) (hn : 7 ≤ n) (H : Finset (Sym2 (Fin n))),
      let a : Fin n := ⟨0, by omega⟩
      let b : Fin n := ⟨1, by omega⟩
      let d : Fin n := ⟨2, by omega⟩
      s(a, b) ∉ H → s(a, d) ∉ H → s(b, d) ∉ H →
      componentCount H = 1 →
      (∀ u v, s(u, v) ∈ H → u ≠ v ∧ connectivityEvent u v (H.erase s(u, v))) →
      (∀ v : Fin n, ∃ u w, u ≠ w ∧ s(v, u) ∈ H ∧ s(v, w) ∈ H) →
      (∀ v : Fin n, ∀ u w, u ≠ w → s(v, u) ∈ H → s(v, w) ∈ H →
        ∃ t, t ≠ u ∧ t ≠ w ∧ s(v, t) ∈ H) →
      (H.filter fun e => b ∈ e).card ≤ (H.filter fun e => d ∈ e).card →
      (∀ P ⊂ H, P.Nonempty → componentCount P + componentCount (H \ P) < n + 1) →
      (∀ P ⊂ H, 2 ≤ P.card → connectivityEvent a b (H \ P) → connectivityEvent a d (H \ P) →
        componentCount P + componentCount (H \ P) + 1 < n + 1) →
      H.card + 3 ≤ 3 * (H.card + 1 - n) →
      n + 2 ≤ 2 * (H.card + 1 - n) →
      (∃ f ∈ H, ∃ U ⊆ H, ¬ connectivityEvent a b U ∧ ¬ connectivityEvent a d U ∧
        connectivityEvent a b (insert f U) ∧ connectivityEvent a d (insert f U)) →
      4 < H.card + 1 - n →
      ∀ j : ℕ, 0 < j → j + 1 < H.card + 1 - n →
      j + 4 ≤ n →
      let x := fun A => if connectivityEvent a b A then (1 : ℤ) else 0
      let y := fun A => if connectivityEvent a d A then (1 : ℤ) else 0
      0 ≤ ∑ R ∈ H.powerset,
        let B := H \ R
        let L := n + 1 - (componentCount R + componentCount B)
        ((L - 1).choose j : ℤ) * ((x R - x B) * (y R - y B))

section Helpers
noncomputable section

private lemma walk_const {V T : Type*} {F : Finset (Sym2 V)} (f : V → T)
    (h : ∀ u v, s(u, v) ∈ F → f u = f v) {x y : V} (hc : CE x y F) : f x = f y := by
  obtain ⟨w⟩ := hc
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (h _ _ hadj.1).trans ih

private lemma mem_conn {V : Type*} {F : Finset (Sym2 V)} {u v : V} (h : s(u, v) ∈ F) :
    CE u v F := by
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.rfl
  · exact SimpleGraph.Adj.reachable ⟨h, huv⟩

private lemma prod_nonneg_of_eq_left (u p q : Prop) :
    0 ≤ ((if u then (1 : ℤ) else 0) - (if p then 1 else 0)) *
        ((if u then (1 : ℤ) else 0) - (if q then 1 else 0)) := by
  by_cases hu : u <;> by_cases hp : p <;> by_cases hq : q <;> simp [hu, hp, hq]

private lemma prod_nonneg_of_eq_right (p q u : Prop) :
    0 ≤ ((if p then (1 : ℤ) else 0) - (if u then 1 else 0)) *
        ((if q then (1 : ℤ) else 0) - (if u then 1 else 0)) := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hu : u <;> simp [hp, hq, hu]

/-- Unconditional elimination of `s(b, d) ∈ H`: every summand is pointwise `≥ 0`. -/
private lemma sum_nonneg_of_bd_mem {n : ℕ} (H : Finset (Sym2 (Fin n))) (a b d : Fin n)
    (hbd : s(b, d) ∈ H) (j : ℕ) :
    let x := fun A => if CE a b A then (1 : ℤ) else 0
    let y := fun A => if CE a d A then (1 : ℤ) else 0
    0 ≤ ∑ R ∈ H.powerset,
      let B := H \ R
      let L := n + 1 - (CC R + CC B)
      ((L - 1).choose j : ℤ) * ((x R - x B) * (y R - y B)) := by
  dsimp only
  refine sum_nonneg fun R hR => ?_
  have hcoeff : (0 : ℤ) ≤ (((n + 1 - (CC R + CC (H \ R)) - 1).choose j : ℕ) : ℤ) :=
    Int.natCast_nonneg _
  refine mul_nonneg hcoeff ?_
  by_cases hmem : s(b, d) ∈ R
  · have hconn : CE b d R := mem_conn hmem
    have hiff : CE a b R ↔ CE a d R :=
      ⟨fun h => h.trans hconn, fun h => h.trans hconn.symm⟩
    simp only [hiff]
    exact prod_nonneg_of_eq_left (CE a d R) (CE a b (H \ R)) (CE a d (H \ R))
  · have hmemB : s(b, d) ∈ H \ R := mem_sdiff.mpr ⟨hbd, hmem⟩
    have hconn : CE b d (H \ R) := mem_conn hmemB
    have hiff : CE a b (H \ R) ↔ CE a d (H \ R) :=
      ⟨fun h => h.trans hconn, fun h => h.trans hconn.symm⟩
    simp only [hiff]
    exact prod_nonneg_of_eq_right (CE a b R) (CE a d R) (CE a d (H \ R))

/-- Exact handshake identity for loopless edge finsets on `Fin n`. -/
private lemma handshake {n : ℕ} (H : Finset (Sym2 (Fin n)))
    (hnl : ∀ u v, s(u, v) ∈ H → u ≠ v) :
    ∑ v : Fin n, (H.filter fun e => v ∈ e).card = 2 * H.card := by
  have h1 : ∀ v : Fin n, (H.filter fun e => v ∈ e).card = ∑ e ∈ H, if v ∈ e then 1 else 0 :=
    fun v => by rw [card_filter]
  simp_rw [h1]
  rw [sum_comm]
  have h2 : ∀ e ∈ H, (∑ v : Fin n, if v ∈ e then (1 : ℕ) else 0) = 2 := by
    intro e he
    induction e using Sym2.ind with | _ u w =>
      have huw : u ≠ w := hnl u w he
      have hfil : (univ.filter fun v : Fin n => v ∈ s(u, w)) = {u, w} := by
        ext v; simp [Sym2.mem_iff]
      rw [← card_filter, hfil, card_pair huw]
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]

private lemma deg_ge_two {n : ℕ} {H : Finset (Sym2 (Fin n))} {v : Fin n}
    (h : ∃ u w, u ≠ w ∧ s(v, u) ∈ H ∧ s(v, w) ∈ H) :
    2 ≤ (H.filter fun e => v ∈ e).card := by
  obtain ⟨u, w, huw, hvu, hvw⟩ := h
  have hne : s(v, u) ≠ s(v, w) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h1⟩ | ⟨h1, h2⟩
    · exact huw h1
    · exact huw (h2.trans h1)
  have hsub : ({s(v, u), s(v, w)} : Finset (Sym2 (Fin n))) ⊆ H.filter (fun e => v ∈ e) := by
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · exact mem_filter.mpr ⟨hvu, Sym2.mem_mk_left v u⟩
    · exact mem_filter.mpr ⟨hvw, Sym2.mem_mk_left v w⟩
  have hc := card_le_card hsub
  rw [card_pair hne] at hc
  exact hc

private lemma deg_ge_three_of_ext {n : ℕ} {H : Finset (Sym2 (Fin n))} {v : Fin n}
    (h2 : ∃ u w, u ≠ w ∧ s(v, u) ∈ H ∧ s(v, w) ∈ H)
    (h3 : ∀ u w, u ≠ w → s(v, u) ∈ H → s(v, w) ∈ H → ∃ t, t ≠ u ∧ t ≠ w ∧ s(v, t) ∈ H) :
    3 ≤ (H.filter fun e => v ∈ e).card := by
  obtain ⟨u, w, huw, hvu, hvw⟩ := h2
  obtain ⟨t, htu, htw, hvt⟩ := h3 u w huw hvu hvw
  have hne1 : s(v, u) ≠ s(v, w) := by
    intro heq; rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact huw h
    · exact huw (h2.trans h1)
  have hne2 : s(v, t) ≠ s(v, u) := by
    intro heq; rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact htu h
    · exact htu (h2.trans h1)
  have hne3 : s(v, t) ≠ s(v, w) := by
    intro heq; rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact htw h
    · exact htw (h2.trans h1)
  have hsub : ({s(v, t), s(v, u), s(v, w)} : Finset (Sym2 (Fin n))) ⊆ H.filter (fun e => v ∈ e) := by
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨hvt, Sym2.mem_mk_left v t⟩
    · exact mem_filter.mpr ⟨hvu, Sym2.mem_mk_left v u⟩
    · exact mem_filter.mpr ⟨hvw, Sym2.mem_mk_left v w⟩
  have hc := card_le_card hsub
  rw [card_insert_of_notMem (by simp [hne2, hne3]), card_pair hne1] at hc
  exact hc

private lemma ext_of_deg_ge_three {n : ℕ} {H : Finset (Sym2 (Fin n))} {v : Fin n}
    (hdeg : 3 ≤ (H.filter fun e => v ∈ e).card) :
    ∀ u w, u ≠ w → s(v, u) ∈ H → s(v, w) ∈ H → ∃ t, t ≠ u ∧ t ≠ w ∧ s(v, t) ∈ H := by
  intro u w huw hvu hvw
  have hne : s(v, u) ≠ s(v, w) := by
    intro heq; rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact huw h
    · exact huw (h2.trans h1)
  have hcard : ({s(v, u), s(v, w)} : Finset (Sym2 (Fin n))).card < (H.filter fun e => v ∈ e).card := by
    rw [card_pair hne]; omega
  obtain ⟨e, heF, heNot⟩ := exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨heH, hve⟩ := mem_filter.mp heF
  induction e using Sym2.ind with | _ x y =>
    rcases Sym2.mem_iff.mp hve with hvx | hvy
    · subst x
      refine ⟨y, ?_, ?_, heH⟩
      · intro h; subst h; exact heNot (mem_insert_self _ _)
      · intro h; subst h; exact heNot (mem_insert_of_mem (mem_singleton_self _))
    · subst y
      have hvx' : s(v, x) ∈ H := Sym2.eq_swap ▸ heH
      refine ⟨x, ?_, ?_, hvx'⟩
      · intro h; subst h; exact heNot (by rw [Sym2.eq_swap]; exact mem_insert_self _ _)
      · intro h; subst h; exact heNot (mem_insert_of_mem (by rw [Sym2.eq_swap]; exact mem_singleton_self _))

/-- Transport lemmas under a vertex permutation `σ : Fin n ≃ Fin n`. -/
private lemma conn_map_perm {n : ℕ} (σ : Fin n ≃ Fin n) (A : Finset (Sym2 (Fin n))) (x y : Fin n) :
    CE (σ x) (σ y) (A.map σ.toEmbedding.sym2Map) ↔ CE x y A := by
  have happ : ∀ p r : Fin n, σ.toEmbedding.sym2Map s(p, r) = s(σ p, σ r) := fun _ _ => rfl
  constructor
  · intro h
    let f : Fin n → (spanningGraph A).ConnectedComponent :=
      fun w => (spanningGraph A).connectedComponentMk (σ.symm w)
    have hf : ∀ u v, s(u, v) ∈ A.map σ.toEmbedding.sym2Map → f u = f v := by
      intro u v huv
      obtain ⟨s, hs, hse⟩ := mem_map.mp huv
      induction s using Sym2.ind with | _ p r =>
        rw [happ] at hse
        rcases Sym2.eq_iff.mp hse with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2]; simp only [f, Equiv.symm_apply_apply]
          exact SimpleGraph.ConnectedComponent.sound (mem_conn hs)
        · rw [← h1, ← h2]; simp only [f, Equiv.symm_apply_apply]
          exact SimpleGraph.ConnectedComponent.sound (mem_conn (Sym2.eq_swap ▸ hs))
    have hEq := walk_const f hf h
    simp only [f, Equiv.symm_apply_apply] at hEq
    exact SimpleGraph.ConnectedComponent.eq.mp hEq
  · intro h
    let f : Fin n → (spanningGraph (A.map σ.toEmbedding.sym2Map)).ConnectedComponent :=
      fun v => (spanningGraph (A.map σ.toEmbedding.sym2Map)).connectedComponentMk (σ v)
    have hf : ∀ u v, s(u, v) ∈ A → f u = f v := fun u v huv =>
      SimpleGraph.ConnectedComponent.sound (mem_conn (mem_map.mpr ⟨s(u, v), huv, happ u v⟩))
    exact SimpleGraph.ConnectedComponent.eq.mp (walk_const f hf h)

private lemma count_map_perm {n : ℕ} (σ : Fin n ≃ Fin n) (A : Finset (Sym2 (Fin n))) :
    CC (A.map σ.toEmbedding.sym2Map) = CC A := by
  let g : (spanningGraph (A.map σ.toEmbedding.sym2Map)).ConnectedComponent →
          (spanningGraph A).ConnectedComponent :=
    Quot.lift (fun w => (spanningGraph A).connectedComponentMk (σ.symm w)) fun u v huv => by
      have hconn : CE u v (A.map σ.toEmbedding.sym2Map) := huv
      rw [← σ.apply_symm_apply u, ← σ.apply_symm_apply v] at hconn
      exact SimpleGraph.ConnectedComponent.sound ((conn_map_perm σ A _ _).mp hconn)
  let gInv : (spanningGraph A).ConnectedComponent →
             (spanningGraph (A.map σ.toEmbedding.sym2Map)).ConnectedComponent :=
    Quot.lift (fun v => (spanningGraph (A.map σ.toEmbedding.sym2Map)).connectedComponentMk (σ v)) fun u v huv =>
      SimpleGraph.ConnectedComponent.sound ((conn_map_perm σ A u v).mpr huv)
  have heq : (spanningGraph (A.map σ.toEmbedding.sym2Map)).ConnectedComponent ≃
      (spanningGraph A).ConnectedComponent :=
    { toFun := g
      invFun := gInv
      left_inv := fun c => Quot.inductionOn c fun w => by
        change (spanningGraph (A.map σ.toEmbedding.sym2Map)).connectedComponentMk (σ (σ.symm w)) =
          (spanningGraph (A.map σ.toEmbedding.sym2Map)).connectedComponentMk w
        rw [σ.apply_symm_apply]
      right_inv := fun c => Quot.inductionOn c fun v => by
        change (spanningGraph A).connectedComponentMk (σ.symm (σ v)) =
          (spanningGraph A).connectedComponentMk v
        rw [σ.symm_apply_apply] }
  exact Nat.card_congr heq

private lemma deg_map_perm {n : ℕ} (σ : Fin n ≃ Fin n) (H : Finset (Sym2 (Fin n))) (v : Fin n) :
    ((H.map σ.toEmbedding.sym2Map).filter fun e => σ v ∈ e).card =
      (H.filter fun e => v ∈ e).card := by
  have happ : ∀ p r : Fin n, σ.toEmbedding.sym2Map s(p, r) = s(σ p, σ r) := fun _ _ => rfl
  have hEq : (H.map σ.toEmbedding.sym2Map).filter (fun e => σ v ∈ e) =
      (H.filter fun e => v ∈ e).map σ.toEmbedding.sym2Map := by
    ext e
    simp only [mem_filter, mem_map]
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hv⟩
      refine ⟨t, ⟨ht, ?_⟩, rfl⟩
      induction t using Sym2.ind with | _ p r =>
        rw [happ, Sym2.mem_iff] at hv
        rcases hv with h | h
        · rw [σ.injective h]; exact Sym2.mem_mk_left _ _
        · rw [σ.injective h]; exact Sym2.mem_mk_right _ _
    · rintro ⟨t, ⟨ht, hv⟩, rfl⟩
      refine ⟨⟨t, ht, rfl⟩, ?_⟩
      induction t using Sym2.ind with | _ p r =>
        rw [happ, Sym2.mem_iff]
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
  rw [hEq, card_map]

/-- Existence of a permutation of `Fin n` sending three distinct vertices `(a, b, d)` to `(0, 1, 2)`. -/
private lemma exists_perm_triple {n : ℕ} (hn : 7 ≤ n) (a b d : Fin n)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    ∃ σ : Fin n ≃ Fin n, σ a = ⟨0, by omega⟩ ∧ σ b = ⟨1, by omega⟩ ∧ σ d = ⟨2, by omega⟩ := by
  let x0 : Fin n := ⟨0, by omega⟩
  let x1 : Fin n := ⟨1, by omega⟩
  let x2 : Fin n := ⟨2, by omega⟩
  let σ1 : Fin n ≃ Fin n := Equiv.swap a x0
  have h1a : σ1 a = x0 := Equiv.swap_apply_left a x0
  have h1b : σ1 b ≠ x0 := fun h => hab (σ1.injective (h1a.trans h.symm))
  have h1d : σ1 d ≠ x0 := fun h => had (σ1.injective (h1a.trans h.symm))
  have h1bd : σ1 b ≠ σ1 d := fun h => hbd (σ1.injective h)
  have h01 : x0 ≠ x1 := by simp [x0, x1, Fin.ext_iff]
  have h02 : x0 ≠ x2 := by simp [x0, x2, Fin.ext_iff]
  have h12 : x1 ≠ x2 := by simp [x1, x2, Fin.ext_iff]
  let σ2 : Fin n ≃ Fin n := Equiv.swap (σ1 b) x1
  have h20 : σ2 x0 = x0 := Equiv.swap_apply_of_ne_of_ne h1b.symm h01
  have h2b : σ2 (σ1 b) = x1 := Equiv.swap_apply_left _ _
  have h2d0 : σ2 (σ1 d) ≠ x0 := fun h => h1d (σ2.injective (h.trans h20.symm))
  have h2d1 : σ2 (σ1 d) ≠ x1 := fun h => h1bd (σ2.injective (h2b.trans h.symm))
  let σ3 : Fin n ≃ Fin n := Equiv.swap (σ2 (σ1 d)) x2
  have h30 : σ3 x0 = x0 := Equiv.swap_apply_of_ne_of_ne h2d0.symm h02
  have h31 : σ3 x1 = x1 := Equiv.swap_apply_of_ne_of_ne h2d1.symm h12
  have h3d : σ3 (σ2 (σ1 d)) = x2 := Equiv.swap_apply_left _ _
  refine ⟨σ1.trans (σ2.trans σ3), ?_, ?_, ?_⟩
  · change σ3 (σ2 (σ1 a)) = x0; rw [h1a, h20, h30]
  · change σ3 (σ2 (σ1 b)) = x1; rw [h2b, h31]
  · change σ3 (σ2 (σ1 d)) = x2; rw [h3d]

/-- Full reduction proof for `R2.H2.R1.H1`. -/
private lemma main_core (hH1 : H1) (hH2 : H2) :
    _root_.OMA.R_random_cluster_connectivity_positive_correlation_R2_H2_R1.H1 := by
  intro n H a b d hab had hbd hsab hsad hcc hbr hdeg2 hdeg3 hsep1 hsep2 hcard hpiv hn hk j hj hjhi hj4
  -- Step 1: Unconditionally eliminate s(b, d) ∈ H!
  by_cases hsbd : s(b, d) ∈ H
  · exact sum_nonneg_of_bd_mem H a b d hsbd j
  -- Step 2: Normalize b ↔ d so that deg(b) ≤ deg(d)!
  suffices hnorm : ∀ (b' d' : Fin n),
      a ≠ b' → a ≠ d' → b' ≠ d' →
      s(a, b') ∉ H → s(a, d') ∉ H → s(b', d') ∉ H →
      (∀ v, v ≠ a → v ≠ b' → v ≠ d' →
        ∀ u w, u ≠ w → s(v, u) ∈ H → s(v, w) ∈ H →
        ∃ t, t ≠ u ∧ t ≠ w ∧ s(v, t) ∈ H) →
      (∀ P ⊂ H, 2 ≤ P.card → CE a b' (H \ P) → CE a d' (H \ P) →
        CC P + CC (H \ P) + 1 < n + 1) →
      (∃ f ∈ H, ∃ U ⊆ H, ¬ CE a b' U ∧ ¬ CE a d' U ∧
        CE a b' (insert f U) ∧ CE a d' (insert f U)) →
      (H.filter fun e => b' ∈ e).card ≤ (H.filter fun e => d' ∈ e).card →
      let x := fun A => if CE a b' A then (1 : ℤ) else 0
      let y := fun A => if CE a d' A then (1 : ℤ) else 0
      0 ≤ ∑ R ∈ H.powerset,
        let B := H \ R
        let L := n + 1 - (CC R + CC B)
        ((L - 1).choose j : ℤ) * ((x R - x B) * (y R - y B)) by
    by_cases hdegbd : (H.filter fun e => b ∈ e).card ≤ (H.filter fun e => d ∈ e).card
    · exact hnorm b d hab had hbd hsab hsad hsbd hdeg3 hsep2 hpiv hdegbd
    · have hswap := hnorm d b had hab hbd.symm hsad hsab (Sym2.eq_swap ▸ hsbd)
        (fun v hva hvd hvb => hdeg3 v hva hvb hvd)
        (fun P hP h2 h1 h2' => hsep2 P hP h2 h2' h1)
        (by obtain ⟨f, hf, U, hU, h1, h2, h3, h4⟩ := hpiv; exact ⟨f, hf, U, hU, h2, h1, h4, h3⟩)
        (by omega)
      refine le_trans hswap (le_of_eq ?_)
      refine sum_congr rfl fun R _ => ?_
      ring
  intro b' d' hab' had' hbd' hsab' hsad' hsbd' hdeg3' hsep2' hpiv' hdegbd
  -- Step 3: Permute (a, b', d') to (0, 1, 2)!
  obtain ⟨σ, hσa, hσb, hσd⟩ := exists_perm_triple hn a b' d' hab' had' hbd'
  let emb : Sym2 (Fin n) ↪ Sym2 (Fin n) := σ.toEmbedding.sym2Map
  have happ : ∀ p r : Fin n, emb s(p, r) = s(σ p, σ r) := fun _ _ => rfl
  let H' : Finset (Sym2 (Fin n)) := H.map emb
  let a0 : Fin n := ⟨0, by omega⟩
  let b0 : Fin n := ⟨1, by omega⟩
  let d0 : Fin n := ⟨2, by omega⟩
  change σ a = a0 at hσa
  change σ b' = b0 at hσb
  change σ d' = d0 at hσd
  have hmap_sdiff : ∀ X : Finset (Sym2 (Fin n)), H' \ X.map emb = (H \ X).map emb := by
    intro X; ext e
    simp only [H', mem_sdiff, mem_map]
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hnot⟩
      exact ⟨t, ⟨ht, fun hX => hnot ⟨t, hX, rfl⟩⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hnot⟩, rfl⟩
      exact ⟨⟨t, ht, rfl⟩, fun ⟨t', ht', heq⟩ => hnot (emb.injective heq ▸ ht')⟩
  have hH'_card : H'.card = H.card := card_map emb
  have hmem_iff : ∀ u v : Fin n, s(σ u, σ v) ∈ H' ↔ s(u, v) ∈ H := fun u v => by
    rw [← happ u v]; exact mem_map' emb
  have hsab0 : s(a0, b0) ∉ H' := by rw [← hσa, ← hσb, hmem_iff]; exact hsab'
  have hsad0 : s(a0, d0) ∉ H' := by rw [← hσa, ← hσd, hmem_iff]; exact hsad'
  have hsbd0 : s(b0, d0) ∉ H' := by rw [← hσb, ← hσd, hmem_iff]; exact hsbd'
  have hcc0 : CC H' = 1 := (count_map_perm σ H).trans hcc
  have hbr0 : ∀ u v, s(u, v) ∈ H' → u ≠ v ∧ CE u v (H'.erase s(u, v)) := by
    intro u v huv
    rw [← σ.apply_symm_apply u, ← σ.apply_symm_apply v] at huv ⊢
    rw [hmem_iff] at huv
    obtain ⟨hne, hce⟩ := hbr _ _ huv
    refine ⟨fun h => hne (σ.injective h), ?_⟩
    have her : H'.erase s(σ (σ.symm u), σ (σ.symm v)) = (H.erase s(σ.symm u, σ.symm v)).map emb := by
      rw [← happ, map_erase]
    rw [her]
    exact (conn_map_perm σ _ _ _).mpr hce
  have hdeg2_0 : ∀ v : Fin n, ∃ u w, u ≠ w ∧ s(v, u) ∈ H' ∧ s(v, w) ∈ H' := by
    intro v
    obtain ⟨u, w, huw, h1, h2⟩ := hdeg2 (σ.symm v)
    refine ⟨σ u, σ w, fun h => huw (σ.injective h), ?_, ?_⟩
    · rw [← σ.apply_symm_apply v, hmem_iff]; exact h1
    · rw [← σ.apply_symm_apply v, hmem_iff]; exact h2
  have hdeg3_0 : ∀ v, v ≠ a0 → v ≠ b0 → v ≠ d0 →
      ∀ u w, u ≠ w → s(v, u) ∈ H' → s(v, w) ∈ H' → ∃ t, t ≠ u ∧ t ≠ w ∧ s(v, t) ∈ H' := by
    intro v hva hvb hvd u w huw h1 h2
    have hva' : σ.symm v ≠ a := fun h => hva (by rw [← hσa, ← h, σ.apply_symm_apply])
    have hvb' : σ.symm v ≠ b' := fun h => hvb (by rw [← hσb, ← h, σ.apply_symm_apply])
    have hvd' : σ.symm v ≠ d' := fun h => hvd (by rw [← hσd, ← h, σ.apply_symm_apply])
    rw [← σ.apply_symm_apply v, ← σ.apply_symm_apply u, hmem_iff] at h1
    rw [← σ.apply_symm_apply v, ← σ.apply_symm_apply w, hmem_iff] at h2
    obtain ⟨t, htu, htw, hvt⟩ := hdeg3' (σ.symm v) hva' hvb' hvd' (σ.symm u) (σ.symm w)
      (fun h => huw (σ.symm.injective h)) h1 h2
    refine ⟨σ t, fun h => htu (by rw [← h, σ.symm_apply_apply]),
      fun h => htw (by rw [← h, σ.symm_apply_apply]), ?_⟩
    rw [← σ.apply_symm_apply v, hmem_iff]; exact hvt
  have hdegbd0 : (H'.filter fun e => b0 ∈ e).card ≤ (H'.filter fun e => d0 ∈ e).card := by
    rw [← hσb, ← hσd, deg_map_perm, deg_map_perm]; exact hdegbd
  have hsep1_0 : ∀ P ⊂ H', P.Nonempty → CC P + CC (H' \ P) < n + 1 := by
    intro P hP hne
    obtain ⟨P0, hP0sub, rfl⟩ := subset_map_iff.mp hP.subset
    have hP0ss : P0 ⊂ H :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hP0sub, fun heq => hP.ne (heq ▸ rfl)⟩
    have hP0ne : P0.Nonempty := (map_nonempty).mp hne
    rw [hmap_sdiff, count_map_perm, count_map_perm]
    exact hsep1 P0 hP0ss hP0ne
  have hsep2_0 : ∀ P ⊂ H', 2 ≤ P.card → CE a0 b0 (H' \ P) → CE a0 d0 (H' \ P) →
      CC P + CC (H' \ P) + 1 < n + 1 := by
    intro P hP h2 hc1 hc2
    obtain ⟨P0, hP0sub, rfl⟩ := subset_map_iff.mp hP.subset
    have hP0ss : P0 ⊂ H := Finset.ssubset_iff_subset_ne.mpr ⟨hP0sub, fun heq => hP.ne (heq ▸ rfl)⟩
    rw [card_map] at h2
    rw [hmap_sdiff, ← hσa, ← hσb, conn_map_perm] at hc1
    rw [hmap_sdiff, ← hσa, ← hσd, conn_map_perm] at hc2
    rw [hmap_sdiff, count_map_perm, count_map_perm]
    exact hsep2' P0 hP0ss h2 hc1 hc2
  have hpiv0 : ∃ f ∈ H', ∃ U ⊆ H', ¬ CE a0 b0 U ∧ ¬ CE a0 d0 U ∧
      CE a0 b0 (insert f U) ∧ CE a0 d0 (insert f U) := by
    obtain ⟨f, hf, U, hU, h1, h2, h3, h4⟩ := hpiv'
    refine ⟨emb f, mem_map_of_mem emb hf, U.map emb, map_subset_map.mpr hU, ?_, ?_, ?_, ?_⟩
    · rw [← hσa, ← hσb, conn_map_perm]; exact h1
    · rw [← hσa, ← hσd, conn_map_perm]; exact h2
    · rw [← map_insert, ← hσa, ← hσb, conn_map_perm]; exact h3
    · rw [← map_insert, ← hσa, ← hσd, conn_map_perm]; exact h4
  -- Show the correlation sum on H equals the correlation sum on H'!
  have hsum_eq :
      (∑ R ∈ H.powerset,
        let B := H \ R
        let L := n + 1 - (CC R + CC B)
        ((L - 1).choose j : ℤ) *
          (((if CE a b' R then (1 : ℤ) else 0) - (if CE a b' B then 1 else 0)) *
           ((if CE a d' R then (1 : ℤ) else 0) - (if CE a d' B then 1 else 0)))) =
      (∑ R ∈ H'.powerset,
        let B := H' \ R
        let L := n + 1 - (CC R + CC B)
        ((L - 1).choose j : ℤ) *
          (((if CE a0 b0 R then (1 : ℤ) else 0) - (if CE a0 b0 B then 1 else 0)) *
           ((if CE a0 d0 R then (1 : ℤ) else 0) - (if CE a0 d0 B then 1 else 0)))) := by
    refine sum_bij (fun R _ => R.map emb) ?_ ?_ ?_ ?_
    · intro R hR; exact mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp hR))
    · intro R₁ _ R₂ _ h; exact map_inj.mp h
    · intro R' hR'
      obtain ⟨R, hRsub, rfl⟩ := subset_map_iff.mp (mem_powerset.mp hR')
      exact ⟨R, mem_powerset.mpr hRsub, rfl⟩
    · intro R _
      dsimp only
      rw [hmap_sdiff, count_map_perm, count_map_perm, ← hσa, ← hσb, ← hσd,
        conn_map_perm, conn_map_perm, conn_map_perm, conn_map_perm]
  dsimp only
  rw [hsum_eq]
  -- Step 4: Handshake degree-sum bound on H'!
  have hnl0 : ∀ u v, s(u, v) ∈ H' → u ≠ v := fun u v h => (hbr0 u v h).1
  have hhand := handshake H' hnl0
  have hda : 2 ≤ (H'.filter fun e => a0 ∈ e).card := deg_ge_two (hdeg2_0 a0)
  have hdb : 2 ≤ (H'.filter fun e => b0 ∈ e).card := deg_ge_two (hdeg2_0 b0)
  have hdd : 2 ≤ (H'.filter fun e => d0 ∈ e).card := deg_ge_two (hdeg2_0 d0)
  have hcard_ge_n : n ≤ H'.card := by
    have : 3 < H'.card + 1 - n := by rw [hH'_card]; exact hk
    omega
  -- Check whether a0 or b0 has degree 2, OR every vertex has degree ≥ 3!
  by_cases hdeg2_term : (H'.filter fun e => a0 ∈ e).card = 2 ∨ (H'.filter fun e => b0 ∈ e).card = 2
  · -- Branch H1: handshake with 3 terminals ≥ 2 and (n-3) non-terminals ≥ 3 gives 3n - 3 ≤ 2|H'|!
    have hsum_lb : 3 * n - 3 ≤ ∑ v : Fin n, (H'.filter fun e => v ∈ e).card := by
      let T : Finset (Fin n) := {a0, b0, d0}
      have hTcard : T.card = 3 := by
        have h01 : a0 ≠ b0 := by simp [a0, b0, Fin.ext_iff]
        have h02 : a0 ≠ d0 := by simp [a0, d0, Fin.ext_iff]
        have h12 : b0 ≠ d0 := by simp [b0, d0, Fin.ext_iff]
        rw [card_insert_of_notMem (by simp [h01, h02]), card_pair h12]
      have hsplit : ∑ v : Fin n, (H'.filter fun e => v ∈ e).card =
          (∑ v ∈ T, (H'.filter fun e => v ∈ e).card) +
          (∑ v ∈ univ \ T, (H'.filter fun e => v ∈ e).card) := by
        rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ T)]
      rw [hsplit]
      have h1 : 2 * T.card ≤ ∑ v ∈ T, (H'.filter fun e => v ∈ e).card := by
        rw [mul_comm, ← smul_eq_mul, ← sum_const]
        exact sum_le_sum fun v _ => deg_ge_two (hdeg2_0 v)
      have h2 : 3 * (univ \ T).card ≤ ∑ v ∈ univ \ T, (H'.filter fun e => v ∈ e).card := by
        rw [mul_comm, ← smul_eq_mul, ← sum_const]
        refine sum_le_sum fun v hv => ?_
        have hnotT : v ∉ T := (mem_sdiff.mp hv).2
        simp only [T, mem_insert, mem_singleton, not_or] at hnotT
        exact deg_ge_three_of_ext (hdeg2_0 v) (hdeg3_0 v hnotT.1 hnotT.2.1 hnotT.2.2)
      have hcomp : (univ \ T).card = n - 3 := by
        rw [card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin, hTcard]
      omega
    have hcard_tight : H'.card ≤ 3 * (H'.card + 1 - n) := by omega
    have hn_tight : n ≤ 2 * (H'.card + 1 - n) + 1 := by omega
    exact hH1 n hn H' hsab0 hsad0 hsbd0 hcc0 hbr0 hdeg2_0 hdeg3_0 hdegbd0 hdeg2_term
      hsep1_0 hsep2_0 hcard_tight hn_tight hpiv0 (by rw [hH'_card]; exact hk)
      j hj (by rw [hH'_card]; exact hjhi) hj4
  · -- Branch H2: EVERY vertex (including a0, b0, d0) has degree ≥ 3!
    push Not at hdeg2_term
    have hda3 : 3 ≤ (H'.filter fun e => a0 ∈ e).card := by omega
    have hdb3 : 3 ≤ (H'.filter fun e => b0 ∈ e).card := by omega
    have hdd3 : 3 ≤ (H'.filter fun e => d0 ∈ e).card := by omega
    have hall3_deg : ∀ v : Fin n, 3 ≤ (H'.filter fun e => v ∈ e).card := by
      intro v
      by_cases hva : v = a0
      · subst hva; exact hda3
      · by_cases hvb : v = b0
        · subst hvb; exact hdb3
        · by_cases hvd : v = d0
          · subst hvd; exact hdd3
          · exact deg_ge_three_of_ext (hdeg2_0 v) (hdeg3_0 v hva hvb hvd)
    have hall3 : ∀ v : Fin n, ∀ u w, u ≠ w → s(v, u) ∈ H' → s(v, w) ∈ H' →
        ∃ t, t ≠ u ∧ t ≠ w ∧ s(v, t) ∈ H' :=
      fun v => ext_of_deg_ge_three (hall3_deg v)
    have hsum_lb : 3 * n ≤ ∑ v : Fin n, (H'.filter fun e => v ∈ e).card := by
      have : ∑ _v : Fin n, (3 : ℕ) ≤ ∑ v : Fin n, (H'.filter fun e => v ∈ e).card :=
        sum_le_sum fun v _ => hall3_deg v
      simpa [Fintype.card_fin, mul_comm] using this
    have hcard_tight : H'.card + 3 ≤ 3 * (H'.card + 1 - n) := by omega
    have hn_tight : n + 2 ≤ 2 * (H'.card + 1 - n) := by omega
    have hk4 : 4 < H'.card + 1 - n := by omega
    exact hH2 n hn H' hsab0 hsad0 hsbd0 hcc0 hbr0 hdeg2_0 hall3 hdegbd0
      hsep1_0 hsep2_0 hcard_tight hn_tight hpiv0 hk4
      j hj (by rw [hH'_card]; exact hjhi) hj4

end
end Helpers

theorem main :
    H1 → H2 → OMA.R_random_cluster_connectivity_positive_correlation_R2_H2_R1.H1 :=
  main_core

end OMA.R_random_cluster_connectivity_positive_correlation_R2_H2_R1_H1_R1
