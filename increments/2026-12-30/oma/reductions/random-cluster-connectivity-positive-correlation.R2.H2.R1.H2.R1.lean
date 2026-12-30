import OMAReductions.R_random_cluster_connectivity_positive_correlation_R2_H2_R1
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.NatCard

-- Reduction random-cluster-connectivity-positive-correlation.R2.H2.R1.H2.R1 of random-cluster-connectivity-positive-correlation.R2.H2.R1.H2
-- Credit: @Magicalliuning.
-- Parent lower-moment reduction R2.H2.R1 (#404236) and R2 (#351913).

/-!
Strengthens and splits the connected 4-terminal lower-moment core (`R2.H2.R1.H2`):
1. **Unconditional `K_{2,2}` cross-edge elimination**: whenever all four cross edges
   `s(a, c), s(a, d), s(b, c), s(b, d)` belong to `H`, for every partition `(R, B)` of `H`
   all 16 subsets of those four edges force `(x R - x B) * (y R - y B) ≥ 0` pointwise:
   - `≥ 3` cross edges in `R` (or in `B`) force both `a ~ b` and `c ~ d` on that side;
   - `2` cross edges sharing a vertex force either `x R = x B = 1` or `y R = y B = 1`;
   - `2` opposite cross edges (`{s(a,c), s(b,d)}` vs `{s(a,d), s(b,c)}`) force `x R = y R`
     and `x B = y B`, giving `(x R - x B)^2 ≥ 0`.
   Thus the entire correlation sum is nonnegative and we may assume
   `¬ (s(a, c) ∈ H ∧ s(a, d) ∈ H ∧ s(b, c) ∈ H ∧ s(b, d) ∈ H)`.
2. **Full `D_4` terminal canonicalization**: using `a ↔ b`, `c ↔ d`, and `(a, b) ↔ (c, d)`
   symmetry together with vertex permutation `Equiv.Perm (Fin n)`, normalizes the four
   terminals to `(0, 1, 2, 3)` with `deg 0 ≤ deg 1`, `deg 2 ≤ deg 3`, and `deg 0 ≤ deg 2`
   (making `0` a minimum-degree terminal).
3. **Minimum-degree split**:
   - `H1`: canonical `K_{2,2}`-free 4-terminal branch where terminal `0` has exact degree `2`
     (`deg 0 = 2`, `n ≤ 2k + 2`).
   - `H2`: canonical `K_{2,2}`-free 4-terminal cubic-or-denser core (`∀ v, deg v ≥ 3`),
     where the handshake identity `∑ v, deg v = 2 * H.card ≥ 3 * n` eliminates `k = 4` and
     four edge-count layers (`H.card + 3 ≤ 3k`, `n + 2 ≤ 2k`, `4 < k`).
-/

namespace OMA.R_random_cluster_connectivity_positive_correlation_R2_H2_R1_H2_R1

open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE

/-- Canonical `K_{2,2}`-free 4-terminal lower-moment core with terminals `(0, 1, 2, 3)`,
`deg 0 = 2`, `deg 0 ≤ deg 1`, `deg 2 ≤ deg 3`, `deg 0 ≤ deg 2`, and `n ≤ 2k + 2`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (hn : 7 ≤ n) (H : Finset (Sym2 (Fin n))),
      let a : Fin n := ⟨0, by omega⟩
      let b : Fin n := ⟨1, by omega⟩
      let c : Fin n := ⟨2, by omega⟩
      let d : Fin n := ⟨3, by omega⟩
      s(a, b) ∉ H → s(c, d) ∉ H →
      ¬ (s(a, c) ∈ H ∧ s(a, d) ∈ H ∧ s(b, c) ∈ H ∧ s(b, d) ∈ H) →
      componentCount H = 1 →
      (∀ u v, s(u, v) ∈ H → u ≠ v ∧ connectivityEvent u v (H.erase s(u, v))) →
      (∀ v : Fin n, ∃ u w, u ≠ w ∧ s(v, u) ∈ H ∧ s(v, w) ∈ H) →
      (∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
        ∀ u w, u ≠ w → s(v, u) ∈ H → s(v, w) ∈ H →
        ∃ t, t ≠ u ∧ t ≠ w ∧ s(v, t) ∈ H) →
      (H.filter fun e => a ∈ e).card = 2 →
      (H.filter fun e => a ∈ e).card ≤ (H.filter fun e => b ∈ e).card →
      (H.filter fun e => c ∈ e).card ≤ (H.filter fun e => d ∈ e).card →
      (H.filter fun e => a ∈ e).card ≤ (H.filter fun e => c ∈ e).card →
      (∀ P ⊂ H, P.Nonempty → componentCount P + componentCount (H \ P) < n + 1) →
      (∀ P ⊂ H, 2 ≤ P.card → connectivityEvent a b (H \ P) → connectivityEvent c d (H \ P) →
        componentCount P + componentCount (H \ P) + 1 < n + 1) →
      H.card ≤ 3 * (H.card + 1 - n) + 1 →
      n ≤ 2 * (H.card + 1 - n) + 2 →
      (∃ f ∈ H, ∃ U ⊆ H, ¬ connectivityEvent a b U ∧ ¬ connectivityEvent c d U ∧
        connectivityEvent a b (insert f U) ∧ connectivityEvent c d (insert f U)) →
      3 < H.card + 1 - n →
      ∀ j : ℕ, 0 < j → j + 1 < H.card + 1 - n →
      j + 4 ≤ n →
      let x := fun A => if connectivityEvent a b A then (1 : ℤ) else 0
      let y := fun A => if connectivityEvent c d A then (1 : ℤ) else 0
      0 ≤ ∑ R ∈ H.powerset,
        let B := H \ R
        let L := n + 1 - (componentCount R + componentCount B)
        ((L - 1).choose j : ℤ) * ((x R - x B) * (y R - y B))

/-- Canonical `K_{2,2}`-free 4-terminal lower-moment core with terminals `(0, 1, 2, 3)` and
minimum degree `≥ 3` on EVERY vertex (forcing `4 < k`, `H.card + 3 ≤ 3k`, `n + 2 ≤ 2k`). -/
def H2 : Prop :=
  ∀ (n : ℕ) (hn : 7 ≤ n) (H : Finset (Sym2 (Fin n))),
      let a : Fin n := ⟨0, by omega⟩
      let b : Fin n := ⟨1, by omega⟩
      let c : Fin n := ⟨2, by omega⟩
      let d : Fin n := ⟨3, by omega⟩
      s(a, b) ∉ H → s(c, d) ∉ H →
      ¬ (s(a, c) ∈ H ∧ s(a, d) ∈ H ∧ s(b, c) ∈ H ∧ s(b, d) ∈ H) →
      componentCount H = 1 →
      (∀ u v, s(u, v) ∈ H → u ≠ v ∧ connectivityEvent u v (H.erase s(u, v))) →
      (∀ v : Fin n, ∃ u w, u ≠ w ∧ s(v, u) ∈ H ∧ s(v, w) ∈ H) →
      (∀ v : Fin n, ∀ u w, u ≠ w → s(v, u) ∈ H → s(v, w) ∈ H →
        ∃ t, t ≠ u ∧ t ≠ w ∧ s(v, t) ∈ H) →
      (H.filter fun e => a ∈ e).card ≤ (H.filter fun e => b ∈ e).card →
      (H.filter fun e => c ∈ e).card ≤ (H.filter fun e => d ∈ e).card →
      (H.filter fun e => a ∈ e).card ≤ (H.filter fun e => c ∈ e).card →
      (∀ P ⊂ H, P.Nonempty → componentCount P + componentCount (H \ P) < n + 1) →
      (∀ P ⊂ H, 2 ≤ P.card → connectivityEvent a b (H \ P) → connectivityEvent c d (H \ P) →
        componentCount P + componentCount (H \ P) + 1 < n + 1) →
      H.card + 3 ≤ 3 * (H.card + 1 - n) →
      n + 2 ≤ 2 * (H.card + 1 - n) →
      (∃ f ∈ H, ∃ U ⊆ H, ¬ connectivityEvent a b U ∧ ¬ connectivityEvent c d U ∧
        connectivityEvent a b (insert f U) ∧ connectivityEvent c d (insert f U)) →
      4 < H.card + 1 - n →
      ∀ j : ℕ, 0 < j → j + 1 < H.card + 1 - n →
      j + 4 ≤ n →
      let x := fun A => if connectivityEvent a b A then (1 : ℤ) else 0
      let y := fun A => if connectivityEvent c d A then (1 : ℤ) else 0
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

private lemma prod_nonneg_of_left_both (p1 p2 q1 q2 : Prop) (h1 : p1) (h2 : q1) :
    0 ≤ ((if p1 then (1 : ℤ) else 0) - (if p2 then 1 else 0)) *
        ((if q1 then (1 : ℤ) else 0) - (if q2 then 1 else 0)) := by
  by_cases hp2 : p2 <;> by_cases hq2 : q2 <;> simp [h1, h2, hp2, hq2]

private lemma prod_nonneg_of_right_both (p1 p2 q1 q2 : Prop) (h1 : p2) (h2 : q2) :
    0 ≤ ((if p1 then (1 : ℤ) else 0) - (if p2 then 1 else 0)) *
        ((if q1 then (1 : ℤ) else 0) - (if q2 then 1 else 0)) := by
  by_cases hp1 : p1 <;> by_cases hq1 : q1 <;> simp [hp1, hq1, h1, h2]

private lemma prod_nonneg_of_x_both (p1 p2 q1 q2 : Prop) (h1 : p1) (h2 : p2) :
    0 ≤ ((if p1 then (1 : ℤ) else 0) - (if p2 then 1 else 0)) *
        ((if q1 then (1 : ℤ) else 0) - (if q2 then 1 else 0)) := by
  simp [h1, h2]

private lemma prod_nonneg_of_y_both (p1 p2 q1 q2 : Prop) (h1 : q1) (h2 : q2) :
    0 ≤ ((if p1 then (1 : ℤ) else 0) - (if p2 then 1 else 0)) *
        ((if q1 then (1 : ℤ) else 0) - (if q2 then 1 else 0)) := by
  simp [h1, h2]

private lemma prod_nonneg_of_both_iff (p1 p2 q1 q2 : Prop) (h1 : p1 ↔ q1) (h2 : p2 ↔ q2) :
    0 ≤ ((if p1 then (1 : ℤ) else 0) - (if p2 then 1 else 0)) *
        ((if q1 then (1 : ℤ) else 0) - (if q2 then 1 else 0)) := by
  simp only [h1, h2]
  exact mul_self_nonneg _

/-- Unconditional elimination of `K_{2,2}` cross-edges `{s(a,c), s(a,d), s(b,c), s(b,d)} ⊆ H`:
every summand is pointwise `≥ 0` across all 16 subsets of the four cross edges. -/
private lemma sum_nonneg_of_k22 {n : ℕ} (H : Finset (Sym2 (Fin n))) (a b c d : Fin n)
    (hac : s(a, c) ∈ H) (had : s(a, d) ∈ H) (hbc : s(b, c) ∈ H) (hbd : s(b, d) ∈ H) (j : ℕ) :
    let x := fun A => if CE a b A then (1 : ℤ) else 0
    let y := fun A => if CE c d A then (1 : ℤ) else 0
    0 ≤ ∑ R ∈ H.powerset,
      let B := H \ R
      let L := n + 1 - (CC R + CC B)
      ((L - 1).choose j : ℤ) * ((x R - x B) * (y R - y B)) := by
  dsimp only
  refine sum_nonneg fun R _ => ?_
  have hcoeff : (0 : ℤ) ≤ (((n + 1 - (CC R + CC (H \ R)) - 1).choose j : ℕ) : ℤ) :=
    Int.natCast_nonneg _
  refine mul_nonneg hcoeff ?_
  have hB : ∀ {e}, e ∈ H → e ∉ R → e ∈ H \ R := fun he hnr => mem_sdiff.mpr ⟨he, hnr⟩
  by_cases h1 : s(a, c) ∈ R <;> by_cases h2 : s(a, d) ∈ R <;>
  by_cases h3 : s(b, c) ∈ R <;> by_cases h4 : s(b, d) ∈ R
  · -- 1111
    exact prod_nonneg_of_left_both _ _ _ _
      ((mem_conn h1).trans (mem_conn h3).symm) ((mem_conn h1).symm.trans (mem_conn h2))
  · -- 1110
    exact prod_nonneg_of_left_both _ _ _ _
      ((mem_conn h1).trans (mem_conn h3).symm) ((mem_conn h1).symm.trans (mem_conn h2))
  · -- 1101
    exact prod_nonneg_of_left_both _ _ _ _
      ((mem_conn h2).trans (mem_conn h4).symm) ((mem_conn h1).symm.trans (mem_conn h2))
  · -- 1100: c~a~d in R, c~b~d in B
    exact prod_nonneg_of_y_both _ _ _ _
      ((mem_conn h1).symm.trans (mem_conn h2))
      ((mem_conn (hB hbc h3)).symm.trans (mem_conn (hB hbd h4)))
  · -- 1011
    exact prod_nonneg_of_left_both _ _ _ _
      ((mem_conn h1).trans (mem_conn h3).symm) ((mem_conn h3).symm.trans (mem_conn h4))
  · -- 1010: a~c~b in R, a~d~b in B
    exact prod_nonneg_of_x_both _ _ _ _
      ((mem_conn h1).trans (mem_conn h3).symm)
      ((mem_conn (hB had h2)).trans (mem_conn (hB hbd h4)).symm)
  · -- 1001: matching {ac, bd} in R, {ad, bc} in B
    have hR1 : CE a c R := mem_conn h1
    have hR4 : CE b d R := mem_conn h4
    have hB2 : CE a d (H \ R) := mem_conn (hB had h2)
    have hB3 : CE b c (H \ R) := mem_conn (hB hbc h3)
    exact prod_nonneg_of_both_iff _ _ _ _
      ⟨fun h => hR1.symm.trans (h.trans hR4), fun h => hR1.trans (h.trans hR4.symm)⟩
      ⟨fun h => hB3.symm.trans (h.symm.trans hB2), fun h => hB2.trans (h.symm.trans hB3.symm)⟩
  · -- 1000
    exact prod_nonneg_of_right_both _ _ _ _
      ((mem_conn (hB had h2)).trans (mem_conn (hB hbd h4)).symm)
      ((mem_conn (hB hbc h3)).symm.trans (mem_conn (hB hbd h4)))
  · -- 0111
    exact prod_nonneg_of_left_both _ _ _ _
      ((mem_conn h2).trans (mem_conn h4).symm) ((mem_conn h3).symm.trans (mem_conn h4))
  · -- 0110: matching {ad, bc} in R, {ac, bd} in B
    have hR2 : CE a d R := mem_conn h2
    have hR3 : CE b c R := mem_conn h3
    have hB1 : CE a c (H \ R) := mem_conn (hB hac h1)
    have hB4 : CE b d (H \ R) := mem_conn (hB hbd h4)
    exact prod_nonneg_of_both_iff _ _ _ _
      ⟨fun h => hR3.symm.trans (h.symm.trans hR2), fun h => hR2.trans (h.symm.trans hR3.symm)⟩
      ⟨fun h => hB1.symm.trans (h.trans hB4), fun h => hB1.trans (h.trans hB4.symm)⟩
  · -- 0101: a~d~b in R, a~c~b in B
    exact prod_nonneg_of_x_both _ _ _ _
      ((mem_conn h2).trans (mem_conn h4).symm)
      ((mem_conn (hB hac h1)).trans (mem_conn (hB hbc h3)).symm)
  · -- 0100
    exact prod_nonneg_of_right_both _ _ _ _
      ((mem_conn (hB hac h1)).trans (mem_conn (hB hbc h3)).symm)
      ((mem_conn (hB hbc h3)).symm.trans (mem_conn (hB hbd h4)))
  · -- 0011: c~b~d in R, c~a~d in B
    exact prod_nonneg_of_y_both _ _ _ _
      ((mem_conn h3).symm.trans (mem_conn h4))
      ((mem_conn (hB hac h1)).symm.trans (mem_conn (hB had h2)))
  · -- 0010
    exact prod_nonneg_of_right_both _ _ _ _
      ((mem_conn (hB had h2)).trans (mem_conn (hB hbd h4)).symm)
      ((mem_conn (hB hac h1)).symm.trans (mem_conn (hB had h2)))
  · -- 0001
    exact prod_nonneg_of_right_both _ _ _ _
      ((mem_conn (hB hac h1)).trans (mem_conn (hB hbc h3)).symm)
      ((mem_conn (hB hac h1)).symm.trans (mem_conn (hB had h2)))
  · -- 0000
    exact prod_nonneg_of_right_both _ _ _ _
      ((mem_conn (hB hac h1)).trans (mem_conn (hB hbc h3)).symm)
      ((mem_conn (hB hac h1)).symm.trans (mem_conn (hB had h2)))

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

/-- Existence of a permutation of `Fin n` sending four distinct vertices `(a, b, c, d)` to `(0, 1, 2, 3)`. -/
private lemma exists_perm_quad {n : ℕ} (hn : 7 ≤ n) (a b c d : Fin n)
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

private lemma ce_symm_iff {V : Type*} {F : Finset (Sym2 V)} {u v : V} :
    CE u v F ↔ CE v u F := ⟨fun h => h.symm, fun h => h.symm⟩

/-- Full reduction proof for `R2.H2.R1.H2`. -/
private lemma main_core (hH1 : H1) (hH2 : H2) :
    _root_.OMA.R_random_cluster_connectivity_positive_correlation_R2_H2_R1.H2 := by
  intro n H a b c d hab hac had hbc hbd hcd hsab hscd hcc hbr hdeg2 hdeg3 hsep1 hsep2 hcard hpiv hn hk j hj hjhi hj4
  -- Step 1: Unconditionally eliminate K_{2,2} cross-edges!
  by_cases hk22 : s(a, c) ∈ H ∧ s(a, d) ∈ H ∧ s(b, c) ∈ H ∧ s(b, d) ∈ H
  · exact sum_nonneg_of_k22 H a b c d hk22.1 hk22.2.1 hk22.2.2.1 hk22.2.2.2 j
  -- Step 2: Normalize via D_4 terminal symmetry so that deg a ≤ deg b, deg c ≤ deg d, deg a ≤ deg c!
  suffices hnorm : ∀ (a' b' c' d' : Fin n),
      a' ≠ b' → a' ≠ c' → a' ≠ d' → b' ≠ c' → b' ≠ d' → c' ≠ d' →
      s(a', b') ∉ H → s(c', d') ∉ H →
      ¬ (s(a', c') ∈ H ∧ s(a', d') ∈ H ∧ s(b', c') ∈ H ∧ s(b', d') ∈ H) →
      (∀ v, v ≠ a' → v ≠ b' → v ≠ c' → v ≠ d' →
        ∀ u w, u ≠ w → s(v, u) ∈ H → s(v, w) ∈ H →
        ∃ t, t ≠ u ∧ t ≠ w ∧ s(v, t) ∈ H) →
      (∀ P ⊂ H, 2 ≤ P.card → CE a' b' (H \ P) → CE c' d' (H \ P) →
        CC P + CC (H \ P) + 1 < n + 1) →
      (∃ f ∈ H, ∃ U ⊆ H, ¬ CE a' b' U ∧ ¬ CE c' d' U ∧
        CE a' b' (insert f U) ∧ CE c' d' (insert f U)) →
      (H.filter fun e => a' ∈ e).card ≤ (H.filter fun e => b' ∈ e).card →
      (H.filter fun e => c' ∈ e).card ≤ (H.filter fun e => d' ∈ e).card →
      (H.filter fun e => a' ∈ e).card ≤ (H.filter fun e => c' ∈ e).card →
      let x := fun A => if CE a' b' A then (1 : ℤ) else 0
      let y := fun A => if CE c' d' A then (1 : ℤ) else 0
      0 ≤ ∑ R ∈ H.powerset,
        let B := H \ R
        let L := n + 1 - (CC R + CC B)
        ((L - 1).choose j : ℤ) * ((x R - x B) * (y R - y B)) by
    -- Helper: normalize (a', b') and (c', d') separately, then swap pairs if needed!
    have hpair_norm : ∀ (a₁ b₁ c₁ d₁ : Fin n),
        a₁ ≠ b₁ → a₁ ≠ c₁ → a₁ ≠ d₁ → b₁ ≠ c₁ → b₁ ≠ d₁ → c₁ ≠ d₁ →
        s(a₁, b₁) ∉ H → s(c₁, d₁) ∉ H →
        ¬ (s(a₁, c₁) ∈ H ∧ s(a₁, d₁) ∈ H ∧ s(b₁, c₁) ∈ H ∧ s(b₁, d₁) ∈ H) →
        (∀ v, v ≠ a₁ → v ≠ b₁ → v ≠ c₁ → v ≠ d₁ →
          ∀ u w, u ≠ w → s(v, u) ∈ H → s(v, w) ∈ H →
          ∃ t, t ≠ u ∧ t ≠ w ∧ s(v, t) ∈ H) →
        (∀ P ⊂ H, 2 ≤ P.card → CE a₁ b₁ (H \ P) → CE c₁ d₁ (H \ P) →
          CC P + CC (H \ P) + 1 < n + 1) →
        (∃ f ∈ H, ∃ U ⊆ H, ¬ CE a₁ b₁ U ∧ ¬ CE c₁ d₁ U ∧
          CE a₁ b₁ (insert f U) ∧ CE c₁ d₁ (insert f U)) →
        (H.filter fun e => a₁ ∈ e).card ≤ (H.filter fun e => b₁ ∈ e).card →
        (H.filter fun e => c₁ ∈ e).card ≤ (H.filter fun e => d₁ ∈ e).card →
        let x := fun A => if CE a₁ b₁ A then (1 : ℤ) else 0
        let y := fun A => if CE c₁ d₁ A then (1 : ℤ) else 0
        0 ≤ ∑ R ∈ H.powerset,
          let B := H \ R
          let L := n + 1 - (CC R + CC B)
          ((L - 1).choose j : ℤ) * ((x R - x B) * (y R - y B)) := by
      intro a₁ b₁ c₁ d₁ h1 h2 h3 h4 h5 h6 hs1 hs2 hk' hd3 hs2' hp' hda hdc
      by_cases hacd : (H.filter fun e => a₁ ∈ e).card ≤ (H.filter fun e => c₁ ∈ e).card
      · exact hnorm a₁ b₁ c₁ d₁ h1 h2 h3 h4 h5 h6 hs1 hs2 hk' hd3 hs2' hp' hda hdc hacd
      · have hsw := hnorm c₁ d₁ a₁ b₁ h6 h2.symm h4.symm h3.symm h5.symm h1 hs2 hs1
          (fun ⟨hca, hcb, hda', hdb⟩ => hk'
            ⟨Sym2.eq_swap ▸ hca, Sym2.eq_swap ▸ hda', Sym2.eq_swap ▸ hcb, Sym2.eq_swap ▸ hdb⟩)
          (fun v hvc hvd hva hvb => hd3 v hva hvb hvc hvd)
          (fun P hP h2p hc1 hc2 => hs2' P hP h2p hc2 hc1)
          (by obtain ⟨f, hf, U, hU, u1, u2, u3, u4⟩ := hp'; exact ⟨f, hf, U, hU, u2, u1, u4, u3⟩)
          hdc hda (by omega)
        refine le_trans hsw (le_of_eq ?_)
        refine sum_congr rfl fun R _ => ?_
        ring
    have hab_norm : ∀ (a₁ b₁ c₁ d₁ : Fin n),
        a₁ ≠ b₁ → a₁ ≠ c₁ → a₁ ≠ d₁ → b₁ ≠ c₁ → b₁ ≠ d₁ → c₁ ≠ d₁ →
        s(a₁, b₁) ∉ H → s(c₁, d₁) ∉ H →
        ¬ (s(a₁, c₁) ∈ H ∧ s(a₁, d₁) ∈ H ∧ s(b₁, c₁) ∈ H ∧ s(b₁, d₁) ∈ H) →
        (∀ v, v ≠ a₁ → v ≠ b₁ → v ≠ c₁ → v ≠ d₁ →
          ∀ u w, u ≠ w → s(v, u) ∈ H → s(v, w) ∈ H →
          ∃ t, t ≠ u ∧ t ≠ w ∧ s(v, t) ∈ H) →
        (∀ P ⊂ H, 2 ≤ P.card → CE a₁ b₁ (H \ P) → CE c₁ d₁ (H \ P) →
          CC P + CC (H \ P) + 1 < n + 1) →
        (∃ f ∈ H, ∃ U ⊆ H, ¬ CE a₁ b₁ U ∧ ¬ CE c₁ d₁ U ∧
          CE a₁ b₁ (insert f U) ∧ CE c₁ d₁ (insert f U)) →
        (H.filter fun e => a₁ ∈ e).card ≤ (H.filter fun e => b₁ ∈ e).card →
        let x := fun A => if CE a₁ b₁ A then (1 : ℤ) else 0
        let y := fun A => if CE c₁ d₁ A then (1 : ℤ) else 0
        0 ≤ ∑ R ∈ H.powerset,
          let B := H \ R
          let L := n + 1 - (CC R + CC B)
          ((L - 1).choose j : ℤ) * ((x R - x B) * (y R - y B)) := by
      intro a₁ b₁ c₁ d₁ h1 h2 h3 h4 h5 h6 hs1 hs2 hk' hd3 hs2' hp' hda
      by_cases hdc : (H.filter fun e => c₁ ∈ e).card ≤ (H.filter fun e => d₁ ∈ e).card
      · exact hpair_norm a₁ b₁ c₁ d₁ h1 h2 h3 h4 h5 h6 hs1 hs2 hk' hd3 hs2' hp' hda hdc
      · have hsw := hpair_norm a₁ b₁ d₁ c₁ h1 h3 h2 h5 h4 h6.symm hs1 (Sym2.eq_swap ▸ hs2)
          (fun ⟨had', hac', hbd', hbc'⟩ => hk' ⟨hac', had', hbc', hbd'⟩)
          (fun v hva hvb hvd hvc => hd3 v hva hvb hvc hvd)
          (fun P hP h2p hc1 hc2 => hs2' P hP h2p hc1 hc2.symm)
          (by obtain ⟨f, hf, U, hU, u1, u2, u3, u4⟩ := hp'
              exact ⟨f, hf, U, hU, u1, fun h => u2 h.symm, u3, u4.symm⟩)
          hda (by omega)
        refine le_trans hsw (le_of_eq ?_)
        refine sum_congr rfl fun R _ => ?_
        simp only [ce_symm_iff (u := d₁) (v := c₁)]
    by_cases hda : (H.filter fun e => a ∈ e).card ≤ (H.filter fun e => b ∈ e).card
    · exact hab_norm a b c d hab hac had hbc hbd hcd hsab hscd hk22 hdeg3 hsep2 hpiv hda
    · have hsw := hab_norm b a c d hab.symm hbc hbd hac had hcd (Sym2.eq_swap ▸ hsab) hscd
        (fun ⟨hbc', hbd', hac', had'⟩ => hk22 ⟨hac', had', hbc', hbd'⟩)
        (fun v hvb hva hvc hvd => hdeg3 v hva hvb hvc hvd)
        (fun P hP h2p hc1 hc2 => hsep2 P hP h2p hc1.symm hc2)
        (by obtain ⟨f, hf, U, hU, u1, u2, u3, u4⟩ := hpiv
            exact ⟨f, hf, U, hU, fun h => u1 h.symm, u2, u3.symm, u4⟩)
        (by omega)
      refine le_trans hsw (le_of_eq ?_)
      refine sum_congr rfl fun R _ => ?_
      simp only [ce_symm_iff (u := b) (v := a)]
  intro a' b' c' d' hab' hac' had' hbc' hbd' hcd' hsab' hscd' hk22' hdeg3' hsep2' hpiv' hda_b hdc_d hda_c
  -- Step 3: Permute (a', b', c', d') to (0, 1, 2, 3)!
  obtain ⟨σ, hσa, hσb, hσc, hσd⟩ := exists_perm_quad hn a' b' c' d' hab' hac' had' hbc' hbd' hcd'
  let emb : Sym2 (Fin n) ↪ Sym2 (Fin n) := σ.toEmbedding.sym2Map
  have happ : ∀ p r : Fin n, emb s(p, r) = s(σ p, σ r) := fun _ _ => rfl
  let H' : Finset (Sym2 (Fin n)) := H.map emb
  let a0 : Fin n := ⟨0, by omega⟩
  let b0 : Fin n := ⟨1, by omega⟩
  let c0 : Fin n := ⟨2, by omega⟩
  let d0 : Fin n := ⟨3, by omega⟩
  change σ a' = a0 at hσa
  change σ b' = b0 at hσb
  change σ c' = c0 at hσc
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
  have hscd0 : s(c0, d0) ∉ H' := by rw [← hσc, ← hσd, hmem_iff]; exact hscd'
  have hk22_0 : ¬ (s(a0, c0) ∈ H' ∧ s(a0, d0) ∈ H' ∧ s(b0, c0) ∈ H' ∧ s(b0, d0) ∈ H') := by
    rw [← hσa, ← hσb, ← hσc, ← hσd, hmem_iff, hmem_iff, hmem_iff, hmem_iff]
    exact hk22'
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
  have hdeg3_0 : ∀ v, v ≠ a0 → v ≠ b0 → v ≠ c0 → v ≠ d0 →
      ∀ u w, u ≠ w → s(v, u) ∈ H' → s(v, w) ∈ H' → ∃ t, t ≠ u ∧ t ≠ w ∧ s(v, t) ∈ H' := by
    intro v hva hvb hvc hvd u w huw h1 h2
    have hva' : σ.symm v ≠ a' := fun h => hva (by rw [← hσa, ← h, σ.apply_symm_apply])
    have hvb' : σ.symm v ≠ b' := fun h => hvb (by rw [← hσb, ← h, σ.apply_symm_apply])
    have hvc' : σ.symm v ≠ c' := fun h => hvc (by rw [← hσc, ← h, σ.apply_symm_apply])
    have hvd' : σ.symm v ≠ d' := fun h => hvd (by rw [← hσd, ← h, σ.apply_symm_apply])
    rw [← σ.apply_symm_apply v, ← σ.apply_symm_apply u, hmem_iff] at h1
    rw [← σ.apply_symm_apply v, ← σ.apply_symm_apply w, hmem_iff] at h2
    obtain ⟨t, htu, htw, hvt⟩ := hdeg3' (σ.symm v) hva' hvb' hvc' hvd' (σ.symm u) (σ.symm w)
      (fun h => huw (σ.symm.injective h)) h1 h2
    refine ⟨σ t, fun h => htu (by rw [← h, σ.symm_apply_apply]),
      fun h => htw (by rw [← h, σ.symm_apply_apply]), ?_⟩
    rw [← σ.apply_symm_apply v, hmem_iff]; exact hvt
  have hda_b0 : (H'.filter fun e => a0 ∈ e).card ≤ (H'.filter fun e => b0 ∈ e).card := by
    rw [← hσa, ← hσb, deg_map_perm, deg_map_perm]; exact hda_b
  have hdc_d0 : (H'.filter fun e => c0 ∈ e).card ≤ (H'.filter fun e => d0 ∈ e).card := by
    rw [← hσc, ← hσd, deg_map_perm, deg_map_perm]; exact hdc_d
  have hda_c0 : (H'.filter fun e => a0 ∈ e).card ≤ (H'.filter fun e => c0 ∈ e).card := by
    rw [← hσa, ← hσc, deg_map_perm, deg_map_perm]; exact hda_c
  have hsep1_0 : ∀ P ⊂ H', P.Nonempty → CC P + CC (H' \ P) < n + 1 := by
    intro P hP hne
    obtain ⟨P0, hP0sub, rfl⟩ := subset_map_iff.mp hP.subset
    have hP0ss : P0 ⊂ H :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hP0sub, fun heq => hP.ne (heq ▸ rfl)⟩
    have hP0ne : P0.Nonempty := (map_nonempty).mp hne
    rw [hmap_sdiff, count_map_perm, count_map_perm]
    exact hsep1 P0 hP0ss hP0ne
  have hsep2_0 : ∀ P ⊂ H', 2 ≤ P.card → CE a0 b0 (H' \ P) → CE c0 d0 (H' \ P) →
      CC P + CC (H' \ P) + 1 < n + 1 := by
    intro P hP h2 hc1 hc2
    obtain ⟨P0, hP0sub, rfl⟩ := subset_map_iff.mp hP.subset
    have hP0ss : P0 ⊂ H := Finset.ssubset_iff_subset_ne.mpr ⟨hP0sub, fun heq => hP.ne (heq ▸ rfl)⟩
    rw [card_map] at h2
    rw [hmap_sdiff, ← hσa, ← hσb, conn_map_perm] at hc1
    rw [hmap_sdiff, ← hσc, ← hσd, conn_map_perm] at hc2
    rw [hmap_sdiff, count_map_perm, count_map_perm]
    exact hsep2' P0 hP0ss h2 hc1 hc2
  have hpiv0 : ∃ f ∈ H', ∃ U ⊆ H', ¬ CE a0 b0 U ∧ ¬ CE c0 d0 U ∧
      CE a0 b0 (insert f U) ∧ CE c0 d0 (insert f U) := by
    obtain ⟨f, hf, U, hU, h1, h2, h3, h4⟩ := hpiv'
    refine ⟨emb f, mem_map_of_mem emb hf, U.map emb, map_subset_map.mpr hU, ?_, ?_, ?_, ?_⟩
    · rw [← hσa, ← hσb, conn_map_perm]; exact h1
    · rw [← hσc, ← hσd, conn_map_perm]; exact h2
    · rw [← map_insert, ← hσa, ← hσb, conn_map_perm]; exact h3
    · rw [← map_insert, ← hσc, ← hσd, conn_map_perm]; exact h4
  have hsum_eq :
      (∑ R ∈ H.powerset,
        let B := H \ R
        let L := n + 1 - (CC R + CC B)
        ((L - 1).choose j : ℤ) *
          (((if CE a' b' R then (1 : ℤ) else 0) - (if CE a' b' B then 1 else 0)) *
           ((if CE c' d' R then (1 : ℤ) else 0) - (if CE c' d' B then 1 else 0)))) =
      (∑ R ∈ H'.powerset,
        let B := H' \ R
        let L := n + 1 - (CC R + CC B)
        ((L - 1).choose j : ℤ) *
          (((if CE a0 b0 R then (1 : ℤ) else 0) - (if CE a0 b0 B then 1 else 0)) *
           ((if CE c0 d0 R then (1 : ℤ) else 0) - (if CE c0 d0 B then 1 else 0)))) := by
    refine sum_bij (fun R _ => R.map emb) ?_ ?_ ?_ ?_
    · intro R hR; exact mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp hR))
    · intro R₁ _ R₂ _ h; exact map_inj.mp h
    · intro R' hR'
      obtain ⟨R, hRsub, rfl⟩ := subset_map_iff.mp (mem_powerset.mp hR')
      exact ⟨R, mem_powerset.mpr hRsub, rfl⟩
    · intro R _
      dsimp only
      rw [hmap_sdiff, count_map_perm, count_map_perm, ← hσa, ← hσb, ← hσc, ← hσd,
        conn_map_perm, conn_map_perm, conn_map_perm, conn_map_perm]
  dsimp only
  rw [hsum_eq]
  -- Step 4: Handshake degree-sum split on deg(a0) = 2 vs deg(a0) ≥ 3!
  have hnl0 : ∀ u v, s(u, v) ∈ H' → u ≠ v := fun u v h => (hbr0 u v h).1
  have hhand := handshake H' hnl0
  have hda : 2 ≤ (H'.filter fun e => a0 ∈ e).card := deg_ge_two (hdeg2_0 a0)
  have hcard_ge_n : n ≤ H'.card := by
    have : 3 < H'.card + 1 - n := by rw [hH'_card]; exact hk
    omega
  have hcard0 : H'.card ≤ 3 * (H'.card + 1 - n) + 1 := by rw [hH'_card]; exact hcard
  by_cases hda2 : (H'.filter fun e => a0 ∈ e).card = 2
  · have hn_ub : n ≤ 2 * (H'.card + 1 - n) + 2 := by omega
    exact hH1 n hn H' hsab0 hscd0 hk22_0 hcc0 hbr0 hdeg2_0 hdeg3_0 hda2 hda_b0 hdc_d0 hda_c0
      hsep1_0 hsep2_0 hcard0 hn_ub hpiv0 (by rw [hH'_card]; exact hk)
      j hj (by rw [hH'_card]; exact hjhi) hj4
  · -- Branch H2: deg(a0) ≥ 3 implies EVERY vertex has degree ≥ 3!
    have hda3 : 3 ≤ (H'.filter fun e => a0 ∈ e).card := by omega
    have hdb3 : 3 ≤ (H'.filter fun e => b0 ∈ e).card := by omega
    have hdc3 : 3 ≤ (H'.filter fun e => c0 ∈ e).card := by omega
    have hdd3 : 3 ≤ (H'.filter fun e => d0 ∈ e).card := by omega
    have hall3_deg : ∀ v : Fin n, 3 ≤ (H'.filter fun e => v ∈ e).card := by
      intro v
      by_cases hva : v = a0
      · subst hva; exact hda3
      · by_cases hvb : v = b0
        · subst hvb; exact hdb3
        · by_cases hvc : v = c0
          · subst hvc; exact hdc3
          · by_cases hvd : v = d0
            · subst hvd; exact hdd3
            · exact deg_ge_three_of_ext (hdeg2_0 v) (hdeg3_0 v hva hvb hvc hvd)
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
    exact hH2 n hn H' hsab0 hscd0 hk22_0 hcc0 hbr0 hdeg2_0 hall3 hda_b0 hdc_d0 hda_c0
      hsep1_0 hsep2_0 hcard_tight hn_tight hpiv0 hk4
      j hj (by rw [hH'_card]; exact hjhi) hj4

end
end Helpers

theorem main :
    H1 → H2 → OMA.R_random_cluster_connectivity_positive_correlation_R2_H2_R1.H2 :=
  main_core

end OMA.R_random_cluster_connectivity_positive_correlation_R2_H2_R1_H2_R1
