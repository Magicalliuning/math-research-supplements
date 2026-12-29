import GeneralStructure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Universal logarithmic edge-connectivity, vertex-connectivity, and diameter-2
minimum-degree upper bounds for every half-connected finite simple graph, proved
from first principles via Karger's contraction cut-counting theorem.

Main results:
* `karger_cut_count_pow`: if `G : SimpleGraph (Fin n)` (`2 ≤ n`) is `lam`-edge-connected
  (`1 ≤ lam`), then for every `c ≥ lam`, the number `N(c)` of canonical nontrivial cuts
  of size `≤ c` satisfies `2 ^ lam * N(c) ^ lam ≤ n ^ (2 * c)` (i.e. `N(c) ≤ (1/2) n^(2c/lam)`).
* `edge_conn_disconn_bound`: whenever `2 ≤ n`, `IsEdgeConnected G lam`, and `n ^ 2 < 2 ^ lam`,
  `4 * (2 ^ lam - n ^ 2) * (2 ^ |E(G)| - connectingCount G) ≤ lam * n ^ 2 * 2 ^ |E(G)|`.
* `edge_conn_gt_half`: whenever `2 ≤ n`, `IsEdgeConnected G lam`, and
  `(lam + 2) * n ^ 2 < 2 ^ (lam + 1)`, `2 ^ |E(G)| < 2 * connectingCount G` and
  `¬ IsHalfConnected G`.
* `half_edge_conn_bound`: every half-connected graph `G : SimpleGraph (Fin n)` has a
  nontrivial edge cut `A` of size `k = (cutEdges G A).ncard` satisfying
  `2 ^ (k + 1) ≤ (k + 2) * n ^ 2` (asymptotically `λ(G) ≤ 2 log₂ n + log₂ log₂ n + 1`).
* `diam_two_edge_conn_eq_min_deg` and `half_diam_two_min_deg_bound`: every diameter-`≤ 2`
  graph satisfies `λ(G) = δ(G)`, so every diameter-`≤ 2` half-connected graph has a vertex `v`
  with `2 ^ (G.degree v + 1) ≤ (G.degree v + 2) * n ^ 2`.
* `half_vertex_cut_bound`: every half-connected graph of order `n ≥ 11` has a vertex cut `S`
  leaving `G - S` disconnected (on `≥ 2` vertices) with `2 ^ (S.card + 1) ≤ (S.card + 2) * n ^ 2`. -/
namespace OMA.S_half_connected_spanning_subgraphs.EdgeConnectivity
open SimpleGraph Finset Degenerate Structure
open scoped Classical

/-! ### Part 1: Elementary arithmetic & log-concavity inequalities -/

/-- Log-concavity step for weighted AM-GM in `ℕ`:
`lam^lam * j^(lam - b) * (j - 1)^b ≤ (lam * j - b)^lam` for `1 ≤ lam`, `2 ≤ j`, `b ≤ lam`. -/
private lemma weighted_amgm_nat {lam j b : ℕ} (hlam : 1 ≤ lam) (hj : 2 ≤ j) (hb : b ≤ lam) :
    lam ^ lam * j ^ (lam - b) * (j - 1) ^ b ≤ (lam * j - b) ^ lam := by
  let A : ℕ → ℕ := fun t => (lam * j - t) ^ lam
  let B : ℕ → ℕ := fun t => lam ^ lam * j ^ (lam - t) * (j - 1) ^ t
  have hA0 : B 0 = A 0 := by simp [A, B, mul_pow]
  have hAlam : B lam = A lam := by
    have hsub : lam * j - lam = lam * (j - 1) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    simp [A, B, hsub, mul_pow]
  have hBpos : ∀ t ≤ lam, 0 < B t := fun t _ => by
    have h1 : 0 < lam ^ lam := Nat.pow_pos (by omega)
    have h2 : 0 < j ^ (lam - t) := Nat.pow_pos (by omega)
    have h3 : 0 < (j - 1) ^ t := Nat.pow_pos (by omega)
    positivity
  have hApos : ∀ t ≤ lam, 0 < A t := fun t ht => by
    have hlt : 0 < lam * j - t := by
      have : lam * 2 ≤ lam * j := Nat.mul_le_mul_left lam hj
      omega
    exact Nat.pow_pos hlt
  -- Ratio step equivalence: `A t * B (t+1) ≤ A (t+1) * B t ↔ A t * (j - 1) ≤ A (t+1) * j`.
  have hstep_iff : ∀ t < lam,
      (A t * B (t + 1) ≤ A (t + 1) * B t ↔ A t * (j - 1) ≤ A (t + 1) * j) := by
    intro t ht
    have hc : 0 < lam ^ lam * j ^ (lam - (t + 1)) * (j - 1) ^ t := by
      have h1 : 0 < lam ^ lam := Nat.pow_pos (by omega)
      have h2 : 0 < j ^ (lam - (t + 1)) := Nat.pow_pos (by omega)
      have h3 : 0 < (j - 1) ^ t := Nat.pow_pos (by omega)
      positivity
    have hB1 : B (t + 1) = (lam ^ lam * j ^ (lam - (t + 1)) * (j - 1) ^ t) * (j - 1) := by
      simp only [B, pow_succ]; ring
    have hB0 : B t = (lam ^ lam * j ^ (lam - (t + 1)) * (j - 1) ^ t) * j := by
      have heq : lam - t = (lam - (t + 1)) + 1 := by omega
      simp only [B, heq, pow_succ]; ring
    rw [hB1, hB0]
    have hL : A t * ((lam ^ lam * j ^ (lam - (t + 1)) * (j - 1) ^ t) * (j - 1)) =
        (lam ^ lam * j ^ (lam - (t + 1)) * (j - 1) ^ t) * (A t * (j - 1)) := by ring
    have hR : A (t + 1) * ((lam ^ lam * j ^ (lam - (t + 1)) * (j - 1) ^ t) * j) =
        (lam ^ lam * j ^ (lam - (t + 1)) * (j - 1) ^ t) * (A (t + 1) * j) := by ring
    rw [hL, hR]
    exact Nat.mul_le_mul_left_iff hc
  -- Monotonicity of the step ratio in `t`.
  have hmono_base : ∀ t₁ t₂, t₁ ≤ t₂ → t₂ < lam →
      A (t₂ + 1) * A t₁ ≤ A (t₁ + 1) * A t₂ := by
    intro t₁ t₂ h12 h2
    simp only [A, ← mul_pow]
    refine Nat.pow_le_pow_left ?_ lam
    have hle1 : t₁ + 1 ≤ lam * j := by
      have : lam * 2 ≤ lam * j := Nat.mul_le_mul_left lam hj; omega
    have hle2 : t₂ + 1 ≤ lam * j := by
      have : lam * 2 ≤ lam * j := Nat.mul_le_mul_left lam hj; omega
    zify [hle1, hle2, show t₁ ≤ lam * j by omega, show t₂ ≤ lam * j by omega]
    nlinarith
  have hratio_down : ∀ t₁ t₂, t₁ ≤ t₂ → t₂ < lam →
      A t₂ * (j - 1) ≤ A (t₂ + 1) * j → A t₁ * (j - 1) ≤ A (t₁ + 1) * j := by
    intro t₁ t₂ h12 h2 hle
    have hmb := hmono_base t₁ t₂ h12 h2
    have hpos : 0 < A t₂ := hApos t₂ (by omega)
    have h1 : A t₂ * (A t₁ * (j - 1)) ≤ A t₂ * (A (t₁ + 1) * j) := by
      calc
        A t₂ * (A t₁ * (j - 1)) = A t₁ * (A t₂ * (j - 1)) := by ring
        _ ≤ A t₁ * (A (t₂ + 1) * j) := Nat.mul_le_mul_left _ hle
        _ = (A (t₂ + 1) * A t₁) * j := by ring
        _ ≤ (A (t₁ + 1) * A t₂) * j := Nat.mul_le_mul_right _ hmb
        _ = A t₂ * (A (t₁ + 1) * j) := by ring
    exact Nat.le_of_mul_le_mul_left h1 hpos
  have hratio_up : ∀ t₁ t₂, t₁ ≤ t₂ → t₂ < lam →
      A (t₁ + 1) * j ≤ A t₁ * (j - 1) → A (t₂ + 1) * j ≤ A t₂ * (j - 1) := by
    intro t₁ t₂ h12 h2 hle
    have hmb := hmono_base t₁ t₂ h12 h2
    have hpos : 0 < A t₁ := hApos t₁ (by omega)
    have h1 : A t₁ * (A (t₂ + 1) * j) ≤ A t₁ * (A t₂ * (j - 1)) := by
      calc
        A t₁ * (A (t₂ + 1) * j) = (A (t₂ + 1) * A t₁) * j := by ring
        _ ≤ (A (t₁ + 1) * A t₂) * j := Nat.mul_le_mul_right _ hmb
        _ = A t₂ * (A (t₁ + 1) * j) := by ring
        _ ≤ A t₂ * (A t₁ * (j - 1)) := Nat.mul_le_mul_left _ hle
        _ = A t₁ * (A t₂ * (j - 1)) := by ring
    exact Nat.le_of_mul_le_mul_left h1 hpos
  by_cases hbl : b = lam
  · subst hbl; exact le_of_eq hAlam
  · have hlt : b < lam := by omega
    by_cases hdir : A b * (j - 1) ≤ A (b + 1) * j
    · -- Nondecreasing on `0..b`, so `B t ≤ A t` for all `t ≤ b`.
      have hup : ∀ t ≤ b, B t ≤ A t := by
        intro t
        induction t with
        | zero => intro _; exact le_of_eq hA0
        | succ t ih =>
          intro ht
          have hprev : B t ≤ A t := ih (by omega)
          have hr : A t * B (t + 1) ≤ A (t + 1) * B t :=
            (hstep_iff t (by omega)).mpr (hratio_down t b (by omega) hlt hdir)
          have hpos : 0 < B t := hBpos t (by omega)
          have hmul : B t * B (t + 1) ≤ B t * A (t + 1) := by
            calc
              B t * B (t + 1) ≤ A t * B (t + 1) := Nat.mul_le_mul_right _ hprev
              _ ≤ A (t + 1) * B t := hr
              _ = B t * A (t + 1) := by ring
          exact Nat.le_of_mul_le_mul_left hmul hpos
      exact hup b le_rfl
    · -- Nonincreasing on `b..lam`, so `B t ≤ A t` for all `b ≤ t ≤ lam`.
      have hdir' : A (b + 1) * j ≤ A b * (j - 1) := by omega
      have hdown : ∀ d ≤ lam - b, B (lam - d) ≤ A (lam - d) := by
        intro d
        induction d with
        | zero => intro _; simpa using le_of_eq hAlam
        | succ d ih =>
          intro hd
          have hprev : B (lam - d) ≤ A (lam - d) := ih (by omega)
          let t := lam - (d + 1)
          have ht_succ : t + 1 = lam - d := by omega
          have hr_step : A (t + 1) * j ≤ A t * (j - 1) :=
            hratio_up b t (by omega) (by omega) hdir'
          have hr : A (t + 1) * B t ≤ A t * B (t + 1) := by
            have hc : 0 < lam ^ lam * j ^ (lam - (t + 1)) * (j - 1) ^ t := by
              have h1 : 0 < lam ^ lam := Nat.pow_pos (by omega)
              have h2 : 0 < j ^ (lam - (t + 1)) := Nat.pow_pos (by omega)
              have h3 : 0 < (j - 1) ^ t := Nat.pow_pos (by omega)
              positivity
            have hB1 : B (t + 1) = (lam ^ lam * j ^ (lam - (t + 1)) * (j - 1) ^ t) * (j - 1) := by
              simp only [B, pow_succ]; ring
            have hB0 : B t = (lam ^ lam * j ^ (lam - (t + 1)) * (j - 1) ^ t) * j := by
              have heq : lam - t = (lam - (t + 1)) + 1 := by omega
              simp only [B, heq, pow_succ]; ring
            rw [hB1, hB0]
            have hL : A (t + 1) * ((lam ^ lam * j ^ (lam - (t + 1)) * (j - 1) ^ t) * j) =
                (lam ^ lam * j ^ (lam - (t + 1)) * (j - 1) ^ t) * (A (t + 1) * j) := by ring
            have hR : A t * ((lam ^ lam * j ^ (lam - (t + 1)) * (j - 1) ^ t) * (j - 1)) =
                (lam ^ lam * j ^ (lam - (t + 1)) * (j - 1) ^ t) * (A t * (j - 1)) := by ring
            rw [hL, hR]
            exact Nat.mul_le_mul_left _ hr_step
          rw [ht_succ] at hr
          have hpos : 0 < B (lam - d) := hBpos (lam - d) (by omega)
          have hmul : B (lam - d) * B t ≤ B (lam - d) * A t := by
            calc
              B (lam - d) * B t ≤ A (lam - d) * B t := Nat.mul_le_mul_right _ hprev
              _ ≤ A t * B (lam - d) := hr
              _ = B (lam - d) * A t := by ring
          exact Nat.le_of_mul_le_mul_left hmul hpos
      have hres := hdown (lam - b) le_rfl
      rwa [show lam - (lam - b) = b by omega] at hres

private lemma two_pow_pred_le_half_fact (m : ℕ) (hm : 2 ≤ m) :
    2 * (2 ^ m - 1) ≤ (m + 1).factorial := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm2 : m < 2
    · have : m = 1 := by omega
      subst this; decide
    · have ih' := ih (by omega)
      have hfact_ge : 6 ≤ (m + 1).factorial := by
        calc 6 = (2 + 1).factorial := by decide
          _ ≤ (m + 1).factorial := Nat.factorial_le (by omega)
      have h1 : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by
        have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        rw [pow_succ']; omega
      rw [h1, Nat.factorial_succ]
      have hm4 : 4 ≤ m + 2 := by omega
      nlinarith

private lemma fact_le_sub_fact_mul_pow (n m : ℕ) (hm : m ≤ n) :
    n.factorial ≤ (n - m).factorial * n ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ih' := ih (by omega)
    have hsplit : n - m = (n - (m + 1)) + 1 := by omega
    rw [hsplit, Nat.factorial_succ] at ih'
    have hle : n - (m + 1) + 1 ≤ n := by omega
    rw [pow_succ]
    calc
      n.factorial ≤ (n - (m + 1) + 1) * (n - (m + 1)).factorial * n ^ m := ih'
      _ ≤ n * (n - (m + 1)).factorial * n ^ m := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle)
      _ = (n - (m + 1)).factorial * (n ^ m * n) := by ring

private lemma prod_shift_ratio (m d : ℕ) :
    (∏ j ∈ range d, ((j + 2 : ℚ) / (m + j + 2 : ℚ))) =
      (((m + 1).factorial * (d + 1).factorial : ℕ) : ℚ) /
        (((m + d + 1).factorial : ℕ) : ℚ) := by
  induction d with
  | zero =>
    simp only [range_zero, prod_empty, zero_add, Nat.factorial_one, mul_one, add_zero]
    have hne : (((m + 1).factorial : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    exact (div_self hne).symm
  | succ d ih =>
    rw [prod_range_succ, ih]
    have h1 : (d + 1 + 1).factorial = (d + 2) * (d + 1).factorial := Nat.factorial_succ (d + 1)
    have h2 : (m + (d + 1) + 1).factorial = (m + d + 2) * (m + d + 1).factorial := by
      rw [show m + (d + 1) + 1 = (m + d + 1) + 1 by omega, Nat.factorial_succ]
    have hne1 : (((m + d + 1).factorial : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hne2 : ((m + d + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [h1, h2]
    push_cast
    field_simp

private lemma prod_telescope_inv (d : ℕ) :
    (∏ j ∈ range d, ((j + 1 : ℚ) / (j + 2 : ℚ))) = (1 : ℚ) / (d + 1 : ℚ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [prod_range_succ, ih]
    have h1 : (d + 1 : ℚ) ≠ 0 := by positivity
    have h2 : (d + 1 + 1 : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

private lemma bernoulli_sub_rat {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℚ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1x : 0 ≤ 1 - x := by linarith
    have hmul : (1 - (n : ℚ) * x) * (1 - x) ≤ (1 - x) ^ n * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1x
    have hnx2 : 0 ≤ (n : ℚ) * x * x := by positivity
    linarith

private lemma geom_sum_ident {r : ℚ} (K : ℕ) :
    (1 - r) * (∑ j ∈ range K, r ^ j) = 1 - r ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, mul_add, ih, pow_succ]
    ring

/-! ### Part 2: Partition contraction & Karger's cut-counting theorem -/

/-- A graph `G` on `Fin n` is `lam`-edge-connected if every nonempty proper vertex
subset has at least `lam` incident cut edges. -/
def IsEdgeConnected {n : ℕ} (G : SimpleGraph (Fin n)) (lam : ℕ) : Prop :=
  ∀ A : Finset (Fin n), A.Nonempty → A ≠ univ → lam ≤ (cutEdges G A).ncard

/-- Canonical representatives of all nontrivial bipartitions of `Fin n` (those containing `0`). -/
def canonCuts {n : ℕ} (hn : 1 ≤ n) : Finset (Finset (Fin n)) :=
  univ.filter (fun A : Finset (Fin n) => (⟨0, hn⟩ : Fin n) ∈ A ∧ A ≠ univ)

/-- Number of canonical nontrivial cuts of `G` with at most `c` cut edges. -/
noncomputable def cutCountLe {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 1 ≤ n) (c : ℕ) : ℕ :=
  ((canonCuts hn).filter (fun A => (cutEdges G A).ncard ≤ c)).card

/-- A set partition of `Fin n` into nonempty pairwise-disjoint finsets. -/
def IsPartition {n : ℕ} (P : Finset (Finset (Fin n))) : Prop :=
  (∀ B ∈ P, B.Nonempty) ∧
  (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂) ∧
  (∀ x : Fin n, ∃ B ∈ P, x ∈ B)

/-- A cut `A` is respected by a partition `P` if every block of `P` lies wholly inside `A`
or wholly outside `A`. -/
def Respects {n : ℕ} (P : Finset (Finset (Fin n))) (A : Finset (Fin n)) : Prop :=
  ∀ B ∈ P, B ⊆ A ∨ Disjoint B A

/-- Edges of `G` whose endpoints lie in two distinct blocks of `P`. -/
noncomputable def liveEdges {n : ℕ} (G : SimpleGraph (Fin n))
    (P : Finset (Finset (Fin n))) : Finset (Sym2 (Fin n)) :=
  G.edgeFinset.filter (fun e => ¬ ∃ B ∈ P, ∀ x ∈ e, x ∈ B)

private noncomputable def blockOf {n : ℕ} (P : Finset (Finset (Fin n)))
    (hP : IsPartition P) (x : Fin n) : Finset (Fin n) :=
  Classical.choose (hP.2.2 x)

private lemma blockOf_mem {n : ℕ} {P : Finset (Finset (Fin n))} (hP : IsPartition P) (x : Fin n) :
    blockOf P hP x ∈ P :=
  (Classical.choose_spec (hP.2.2 x)).1

private lemma mem_blockOf {n : ℕ} {P : Finset (Finset (Fin n))} (hP : IsPartition P) (x : Fin n) :
    x ∈ blockOf P hP x :=
  (Classical.choose_spec (hP.2.2 x)).2

private lemma blockOf_unique {n : ℕ} {P : Finset (Finset (Fin n))} (hP : IsPartition P)
    {B : Finset (Fin n)} (hB : B ∈ P) {x : Fin n} (hx : x ∈ B) :
    B = blockOf P hP x := by
  by_contra hne
  exact Finset.disjoint_left.mp (hP.2.1 B hB (blockOf P hP x) (blockOf_mem hP x) hne) hx
    (mem_blockOf hP x)

private def contractBlocks {n : ℕ} (P : Finset (Finset (Fin n)))
    (B₁ B₂ : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  insert (B₁ ∪ B₂) ((P.erase B₁).erase B₂)

private lemma contractBlocks_comm {n : ℕ} (P : Finset (Finset (Fin n)))
    (B₁ B₂ : Finset (Fin n)) :
    contractBlocks P B₁ B₂ = contractBlocks P B₂ B₁ := by
  simp only [contractBlocks, Finset.union_comm, Finset.erase_right_comm]

private noncomputable def contract {n : ℕ} (P : Finset (Finset (Fin n)))
    (hP : IsPartition P) (e : Sym2 (Fin n)) : Finset (Finset (Fin n)) :=
  Sym2.lift ⟨fun u v => contractBlocks P (blockOf P hP u) (blockOf P hP v),
    fun _ _ => contractBlocks_comm P _ _⟩ e

private lemma liveEdges_blocks_ne {n : ℕ} {G : SimpleGraph (Fin n)}
    {P : Finset (Finset (Fin n))} (hP : IsPartition P) {u v : Fin n}
    (he : s(u, v) ∈ liveEdges G P) :
    blockOf P hP u ≠ blockOf P hP v := by
  intro heq
  have hnot := (mem_filter.mp he).2
  apply hnot
  refine ⟨blockOf P hP u, blockOf_mem hP u, fun x hx => ?_⟩
  rcases Sym2.mem_iff.mp hx with rfl | rfl
  · exact mem_blockOf hP _
  · rw [heq]; exact mem_blockOf hP _

private lemma contract_isPartition_and_card {n : ℕ} {G : SimpleGraph (Fin n)}
    {P : Finset (Finset (Fin n))} (hP : IsPartition P) {e : Sym2 (Fin n)}
    (he : e ∈ liveEdges G P) :
    IsPartition (contract P hP e) ∧ (contract P hP e).card + 1 = P.card := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    change IsPartition (contractBlocks P (blockOf P hP u) (blockOf P hP v)) ∧
      (contractBlocks P (blockOf P hP u) (blockOf P hP v)).card + 1 = P.card
    set B₁ := blockOf P hP u
    set B₂ := blockOf P hP v
    have hB₁ : B₁ ∈ P := blockOf_mem hP u
    have hB₂ : B₂ ∈ P := blockOf_mem hP v
    have hne : B₁ ≠ B₂ := liveEdges_blocks_ne hP he
    have hB₂_in : B₂ ∈ P.erase B₁ := mem_erase.mpr ⟨hne.symm, hB₂⟩
    have hnot_in : B₁ ∪ B₂ ∉ (P.erase B₁).erase B₂ := by
      intro hmem
      have hne1 : B₁ ∪ B₂ ≠ B₁ := (mem_erase.mp (mem_erase.mp hmem).2).1
      have hinP : B₁ ∪ B₂ ∈ P := (mem_erase.mp (mem_erase.mp hmem).2).2
      have hdisj := hP.2.1 (B₁ ∪ B₂) hinP B₁ hB₁ hne1
      exact Finset.disjoint_left.mp hdisj (mem_union_left B₂ (mem_blockOf hP u)) (mem_blockOf hP u)
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro B hB
      rcases mem_insert.mp hB with rfl | hB'
      · exact ⟨u, mem_union_left B₂ (mem_blockOf hP u)⟩
      · exact hP.1 B (mem_erase.mp (mem_erase.mp hB').2).2
    · intro C₁ hC₁ C₂ hC₂ hCne
      rcases mem_insert.mp hC₁ with rfl | hC₁' <;>
      rcases mem_insert.mp hC₂ with rfl | hC₂'
      · exact (hCne rfl).elim
      · have hC₂P := (mem_erase.mp (mem_erase.mp hC₂').2).2
        have hC₂_ne1 := (mem_erase.mp (mem_erase.mp hC₂').2).1
        have hC₂_ne2 := (mem_erase.mp hC₂').1
        exact Finset.disjoint_union_left.mpr
          ⟨hP.2.1 B₁ hB₁ C₂ hC₂P hC₂_ne1.symm, hP.2.1 B₂ hB₂ C₂ hC₂P hC₂_ne2.symm⟩
      · have hC₁P := (mem_erase.mp (mem_erase.mp hC₁').2).2
        have hC₁_ne1 := (mem_erase.mp (mem_erase.mp hC₁').2).1
        have hC₁_ne2 := (mem_erase.mp hC₁').1
        exact Finset.disjoint_union_right.mpr
          ⟨hP.2.1 C₁ hC₁P B₁ hB₁ hC₁_ne1, hP.2.1 C₁ hC₁P B₂ hB₂ hC₁_ne2⟩
      · exact hP.2.1 C₁ (mem_erase.mp (mem_erase.mp hC₁').2).2
          C₂ (mem_erase.mp (mem_erase.mp hC₂').2).2 hCne
    · intro x
      set Bx := blockOf P hP x
      by_cases h1 : Bx = B₁
      · exact ⟨B₁ ∪ B₂, mem_insert_self _ _, mem_union_left B₂ (h1 ▸ mem_blockOf hP x)⟩
      · by_cases h2 : Bx = B₂
        · exact ⟨B₁ ∪ B₂, mem_insert_self _ _, mem_union_right B₁ (h2 ▸ mem_blockOf hP x)⟩
        · exact ⟨Bx, mem_insert_of_mem (mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, blockOf_mem hP x⟩⟩),
            mem_blockOf hP x⟩
    · rw [contractBlocks, card_insert_of_notMem hnot_in,
        card_erase_of_mem hB₂_in, card_erase_of_mem hB₁]
      have hP2 : 2 ≤ P.card := by
        have hsub : ({B₁, B₂} : Finset (Finset (Fin n))) ⊆ P := by
          intro B hB; rcases mem_insert.mp hB with rfl | hB'
          · exact hB₁
          · exact (mem_singleton.mp hB') ▸ hB₂
        have := card_le_card hsub
        rwa [card_pair hne] at this
      omega

private lemma mem_cutEdges_pair_iff {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (u v : Fin n) :
    s(u, v) ∈ cutEdges G A ↔ G.Adj u v ∧ ((u ∈ A ∧ v ∉ A) ∨ (v ∈ A ∧ u ∉ A)) := by
  simp only [cutEdges, Set.mem_ofPred_eq, mem_edgeSet, mem_compl]
  constructor
  · rintro ⟨huv, ⟨a, ha, hae⟩, ⟨b, hb, hbe⟩⟩
    refine ⟨huv, ?_⟩
    rcases Sym2.mem_iff.mp hae with rfl | rfl <;>
    rcases Sym2.mem_iff.mp hbe with rfl | rfl
    · exact (hb ha).elim
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
    · exact (hb ha).elim
  · rintro ⟨huv, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
    · exact ⟨huv, ⟨u, hu, Sym2.mem_mk_left _ _⟩, ⟨v, hv, Sym2.mem_mk_right _ _⟩⟩
    · exact ⟨huv, ⟨v, hv, Sym2.mem_mk_right _ _⟩, ⟨u, hu, Sym2.mem_mk_left _ _⟩⟩

private lemma respects_contract_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    {P : Finset (Finset (Fin n))} (hP : IsPartition P) {A : Finset (Fin n)}
    (hres : Respects P A) {e : Sym2 (Fin n)} (he : e ∈ liveEdges G P) :
    Respects (contract P hP e) A ↔ e ∉ cutEdges G A := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    have huv : G.Adj u v := mem_edgeFinset.mp (mem_filter.mp he).1
    set B₁ := blockOf P hP u
    set B₂ := blockOf P hP v
    have hB₁ : B₁ ∈ P := blockOf_mem hP u
    have hB₂ : B₂ ∈ P := blockOf_mem hP v
    have huB₁ : u ∈ B₁ := mem_blockOf hP u
    have hvB₂ : v ∈ B₂ := mem_blockOf hP v
    change Respects (contractBlocks P B₁ B₂) A ↔ s(u, v) ∉ cutEdges G A
    rw [mem_cutEdges_pair_iff]
    constructor
    · intro hrc ⟨_, hcut⟩
      rcases hrc (B₁ ∪ B₂) (mem_insert_self _ _) with hsub | hdisj
      · rcases hcut with ⟨_, hv⟩ | ⟨_, hu⟩
        · exact hv (hsub (mem_union_right B₁ hvB₂))
        · exact hu (hsub (mem_union_left B₂ huB₁))
      · rcases hcut with ⟨hu, _⟩ | ⟨hv, _⟩
        · exact Finset.disjoint_left.mp hdisj (mem_union_left B₂ huB₁) hu
        · exact Finset.disjoint_left.mp hdisj (mem_union_right B₁ hvB₂) hv
    · intro hnc B hB
      rcases mem_insert.mp hB with rfl | hB'
      · rcases hres B₁ hB₁ with h1 | h1 <;> rcases hres B₂ hB₂ with h2 | h2
        · exact Or.inl (Finset.union_subset h1 h2)
        · exact (hnc ⟨huv, Or.inl ⟨h1 huB₁, Finset.disjoint_left.mp h2 hvB₂⟩⟩).elim
        · exact (hnc ⟨huv, Or.inr ⟨h2 hvB₂, Finset.disjoint_left.mp h1 huB₁⟩⟩).elim
        · exact Or.inr (Finset.disjoint_union_left.mpr ⟨h1, h2⟩)
      · exact hres B (mem_erase.mp (mem_erase.mp hB').2).2

private lemma cutEdges_subset_liveEdges {n : ℕ} {G : SimpleGraph (Fin n)}
    {P : Finset (Finset (Fin n))} {A : Finset (Fin n)} (hres : Respects P A)
    {e : Sym2 (Fin n)} (he : e ∈ cutEdges G A) :
    e ∈ liveEdges G P := by
  refine mem_filter.mpr ⟨mem_edgeFinset.mpr he.1, ?_⟩
  rintro ⟨B, hBP, hall⟩
  obtain ⟨a, haA, hae⟩ := he.2.1
  obtain ⟨b, hbAc, hbe⟩ := he.2.2
  have haB : a ∈ B := hall a hae
  have hbB : b ∈ B := hall b hbe
  rcases hres B hBP with hsub | hdisj
  · exact (mem_compl.mp hbAc) (hsub hbB)
  · exact Finset.disjoint_left.mp hdisj haB haA

private lemma two_mul_liveEdges_ge {n lam : ℕ} {G : SimpleGraph (Fin n)}
    (hec : IsEdgeConnected G lam) {P : Finset (Finset (Fin n))} (hP : IsPartition P)
    (hP2 : 2 ≤ P.card) :
    P.card * lam ≤ 2 * (liveEdges G P).card := by
  let L := liveEdges G P
  have hB_ge : ∀ B ∈ P, lam ≤ (L.filter (fun e => e ∈ cutEdges G B)).card := by
    intro B hBP
    have hBne : B.Nonempty := hP.1 B hBP
    have hBnu : B ≠ univ := by
      intro hBu
      have hsub : P ⊆ {B} := by
        intro C hCP
        by_contra hCne
        have hne : C ≠ B := by simpa using hCne
        obtain ⟨x, hxC⟩ := hP.1 C hCP
        exact Finset.disjoint_left.mp (hP.2.1 C hCP B hBP hne) hxC (hBu ▸ mem_univ x)
      have := card_le_card hsub
      rw [card_singleton] at this
      omega
    have hlam_le : lam ≤ (cutEdges G B).ncard := hec B hBne hBnu
    have heq_set : (L.filter (fun e => e ∈ cutEdges G B) : Set (Sym2 (Fin n))) = cutEdges G B := by
      ext e
      simp only [Finset.mem_coe, mem_filter]
      constructor
      · exact fun h => h.2
      · intro he
        refine ⟨mem_filter.mpr ⟨mem_edgeFinset.mpr he.1, ?_⟩, he⟩
        rintro ⟨C, hCP, hall⟩
        obtain ⟨a, haB, hae⟩ := he.2.1
        obtain ⟨b, hbBc, hbe⟩ := he.2.2
        have hCB : C = B := (blockOf_unique hP hCP (hall a hae)).trans (blockOf_unique hP hBP haB).symm
        exact (mem_compl.mp hbBc) (hCB ▸ hall b hbe)
    have hcard_eq : (L.filter (fun e => e ∈ cutEdges G B)).card = (cutEdges G B).ncard := by
      have := congrArg Set.ncard heq_set
      rwa [Set.ncard_coe_finset] at this
    omega
  have he_le : ∀ e ∈ L, (P.filter (fun B => e ∈ cutEdges G B)).card ≤ 2 := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      have hsub' : P.filter (fun B => s(u, v) ∈ cutEdges G B) ⊆
          {blockOf P hP u, blockOf P hP v} := by
        intro B hB
        have hBP := (mem_filter.mp hB).1
        have hcut := (mem_cutEdges_pair_iff G B u v).mp (mem_filter.mp hB).2
        rcases hcut.2 with ⟨huB, _⟩ | ⟨hvB, _⟩
        · rw [blockOf_unique hP hBP huB]; exact mem_insert_self _ _
        · rw [blockOf_unique hP hBP hvB]; exact mem_insert_of_mem (mem_singleton_self _)
      exact (card_le_card hsub').trans (card_le_two)
  have hdouble : ∑ B ∈ P, (L.filter (fun e => e ∈ cutEdges G B)).card =
      ∑ e ∈ L, (P.filter (fun B => e ∈ cutEdges G B)).card := by
    calc
      ∑ B ∈ P, (L.filter (fun e => e ∈ cutEdges G B)).card
          = ∑ B ∈ P, ∑ e ∈ L, if e ∈ cutEdges G B then 1 else 0 := by
            refine sum_congr rfl (fun B _ => ?_); rw [sum_boole, Nat.cast_id]
      _ = ∑ e ∈ L, ∑ B ∈ P, if e ∈ cutEdges G B then 1 else 0 := sum_comm
      _ = ∑ e ∈ L, (P.filter (fun B => e ∈ cutEdges G B)).card := by
            refine sum_congr rfl (fun e _ => ?_); rw [sum_boole, Nat.cast_id]
  calc
    P.card * lam = ∑ _B ∈ P, lam := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ B ∈ P, (L.filter (fun e => e ∈ cutEdges G B)).card := sum_le_sum hB_ge
    _ = ∑ e ∈ L, (P.filter (fun B => e ∈ cutEdges G B)).card := hdouble
    _ ≤ ∑ _e ∈ L, 2 := sum_le_sum he_le
    _ = 2 * L.card := by rw [sum_const, smul_eq_mul, mul_comm]

private lemma respects_canonCuts_card_le {n : ℕ} (hn : 1 ≤ n)
    {P : Finset (Finset (Fin n))} (hP : IsPartition P) :
    ((canonCuts hn).filter (Respects P)).card ≤ 2 ^ (P.card - 1) - 1 := by
  let B₀ := blockOf P hP ⟨0, hn⟩
  have hB₀P : B₀ ∈ P := blockOf_mem hP ⟨0, hn⟩
  let T := (P.erase B₀).powerset.erase (P.erase B₀)
  have hTcard : T.card = 2 ^ (P.card - 1) - 1 := by
    rw [card_erase_of_mem (mem_powerset.mpr Subset.rfl), card_powerset, card_erase_of_mem hB₀P]
  rw [← hTcard]
  refine Finset.card_le_card_of_injOn (fun A => (P.erase B₀).filter (fun B => B ⊆ A)) ?_ ?_
  · intro A hA
    have hAc := (mem_filter.mp hA).1
    have hres := (mem_filter.mp hA).2
    have h0A : (⟨0, hn⟩ : Fin n) ∈ A := (mem_filter.mp hAc).2.1
    have hAnu : A ≠ univ := (mem_filter.mp hAc).2.2
    have hB₀A : B₀ ⊆ A := by
      rcases hres B₀ hB₀P with hsub | hdisj
      · exact hsub
      · exact (Finset.disjoint_left.mp hdisj (mem_blockOf hP ⟨0, hn⟩) h0A).elim
    refine mem_erase.mpr ⟨?_, mem_powerset.mpr (filter_subset _ _)⟩
    intro heq
    apply hAnu
    ext x
    simp only [mem_univ, iff_true]
    by_cases hbx : blockOf P hP x = B₀
    · exact hB₀A (hbx ▸ mem_blockOf hP x)
    · have hmem : blockOf P hP x ∈ P.erase B₀ := mem_erase.mpr ⟨hbx, blockOf_mem hP x⟩
      rw [← heq] at hmem
      exact (mem_filter.mp hmem).2 (mem_blockOf hP x)
  · intro A₁ hA₁ A₂ hA₂ heq
    have hres₁ := (mem_filter.mp hA₁).2
    have hres₂ := (mem_filter.mp hA₂).2
    have h0A₁ : (⟨0, hn⟩ : Fin n) ∈ A₁ := (mem_filter.mp (mem_filter.mp hA₁).1).2.1
    have h0A₂ : (⟨0, hn⟩ : Fin n) ∈ A₂ := (mem_filter.mp (mem_filter.mp hA₂).1).2.1
    have hB₀A₁ : B₀ ⊆ A₁ := (hres₁ B₀ hB₀P).resolve_right
      (fun hd => Finset.disjoint_left.mp hd (mem_blockOf hP _) h0A₁)
    have hB₀A₂ : B₀ ⊆ A₂ := (hres₂ B₀ hB₀P).resolve_right
      (fun hd => Finset.disjoint_left.mp hd (mem_blockOf hP _) h0A₂)
    have hmem_iff (A : Finset (Fin n)) (hres : Respects P A) (x : Fin n) :
        x ∈ A ↔ blockOf P hP x ⊆ A := by
      constructor
      · intro hx
        exact (hres _ (blockOf_mem hP x)).resolve_right
          (fun hd => Finset.disjoint_left.mp hd (mem_blockOf hP x) hx)
      · exact fun hsub => hsub (mem_blockOf hP x)
    ext x
    rw [hmem_iff A₁ hres₁ x, hmem_iff A₂ hres₂ x]
    by_cases hbx : blockOf P hP x = B₀
    · simp [hbx, hB₀A₁, hB₀A₂]
    · have hmem : blockOf P hP x ∈ P.erase B₀ := mem_erase.mpr ⟨hbx, blockOf_mem hP x⟩
      have h := Finset.ext_iff.mp heq (blockOf P hP x)
      simpa [mem_filter, hmem] using h

private lemma rat_prod_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [prod_insert has]
    exact mul_nonneg (hf a (mem_insert_self a s))
      (ih (fun i hi => hf i (mem_insert_of_mem hi)))

private lemma rat_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℚ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [prod_insert has, prod_insert has]
    exact mul_le_mul (hfg a (mem_insert_self a s))
      (ih (fun i hi => hf i (mem_insert_of_mem hi)) (fun i hi => hfg i (mem_insert_of_mem hi)))
      (rat_prod_nonneg s f (fun i hi => hf i (mem_insert_of_mem hi)))
      ((hf a (mem_insert_self a s)).trans (hfg a (mem_insert_self a s)))

/-- Inductive Karger contraction bound on the surviving cuts of size `≤ c`. -/
private lemma karger_count_ind {n lam c k : ℕ} (hn : 1 ≤ n)
    {G : SimpleGraph (Fin n)} (hlam : 1 ≤ lam) (hec : IsEdgeConnected G lam)
    (hk2 : 2 ≤ k) (hck : 2 * c < (k + 1) * lam) :
    ∀ (d : ℕ) (P : Finset (Finset (Fin n))), IsPartition P → P.card = k + d →
      (∏ j ∈ range d, (1 - (2 * c : ℚ) / (((k + 1 + j) * lam : ℕ) : ℚ))) *
        ((((canonCuts hn).filter (fun A => (cutEdges G A).ncard ≤ c)).filter (Respects P)).card : ℚ) ≤
        ((2 ^ (k - 1) - 1 : ℕ) : ℚ) := by
  let S := (canonCuts hn).filter (fun A => (cutEdges G A).ncard ≤ c)
  intro d
  induction d with
  | zero =>
    intro P hP hcard
    simp only [range_zero, prod_empty, one_mul, add_zero] at hcard ⊢
    have hsub : S.filter (Respects P) ⊆ (canonCuts hn).filter (Respects P) :=
      filter_subset_filter _ (filter_subset _ _)
    have hle := (card_le_card hsub).trans (respects_canonCuts_card_le hn hP)
    rw [hcard] at hle
    exact_mod_cast hle
  | succ d ih =>
    intro P hP hcard
    set L := liveEdges G P
    have hP2 : 2 ≤ P.card := by omega
    have h2L : (k + d + 1) * lam ≤ 2 * L.card := by
      have := two_mul_liveEdges_ge hec hP hP2
      rwa [hcard] at this
    have hLpos_nat : 0 < L.card := by
      have : 0 < (k + d + 1) * lam := Nat.mul_pos (by omega) hlam
      omega
    have hLpos : (0 : ℚ) < (L.card : ℚ) := by exact_mod_cast hLpos_nat
    let prodD : ℚ := ∏ j ∈ range d, (1 - (2 * c : ℚ) / (((k + 1 + j) * lam : ℕ) : ℚ))
    have hprodD_nonneg : 0 ≤ prodD := by
      refine rat_prod_nonneg _ _ (fun j _ => ?_)
      have hden_pos : (0 : ℚ) < (((k + 1 + j) * lam : ℕ) : ℚ) := by positivity
      have hnum_le : (2 * c : ℚ) ≤ (((k + 1 + j) * lam : ℕ) : ℚ) := by
        have hnat : 2 * c ≤ (k + 1 + j) * lam := by
          have : (k + 1) * lam ≤ (k + 1 + j) * lam := Nat.mul_le_mul_right lam (by omega)
          omega
        exact_mod_cast hnat
      have hdiv_le : (2 * c : ℚ) / (((k + 1 + j) * lam : ℕ) : ℚ) ≤ 1 :=
        (div_le_one hden_pos).mpr hnum_le
      linarith
    -- Sum `ih` over all live edges `e ∈ L`.
    have hsum_ih : prodD * (∑ e ∈ L, ((S.filter (Respects (contract P hP e))).card : ℚ)) ≤
        (L.card : ℚ) * ((2 ^ (k - 1) - 1 : ℕ) : ℚ) := by
      rw [Finset.mul_sum]
      calc
        ∑ e ∈ L, prodD * ((S.filter (Respects (contract P hP e))).card : ℚ)
            ≤ ∑ _e ∈ L, ((2 ^ (k - 1) - 1 : ℕ) : ℚ) := by
              refine sum_le_sum (fun e he => ?_)
              have ⟨hPc, hcardc⟩ := contract_isPartition_and_card hP he
              exact ih (contract P hP e) hPc (by omega)
        _ = (L.card : ℚ) * ((2 ^ (k - 1) - 1 : ℕ) : ℚ) := by
              rw [sum_const, nsmul_eq_mul]
    -- Double-count surviving `(e, A)` pairs.
    have hswap : (∑ e ∈ L, (S.filter (Respects (contract P hP e))).card) =
        ∑ A ∈ S.filter (Respects P), (L.filter (fun e => e ∉ cutEdges G A)).card := by
      have hsub_each : ∀ e ∈ L, ∀ A ∈ S, Respects (contract P hP e) A → Respects P A := by
        intro e he A _ hrc B hBP
        induction e using Sym2.inductionOn with
        | _ u v =>
          set B₁ := blockOf P hP u
          set B₂ := blockOf P hP v
          by_cases h1 : B = B₁
          · rw [h1]
            rcases hrc (B₁ ∪ B₂) (mem_insert_self _ _) with hsub | hdisj
            · exact Or.inl (Finset.subset_union_left.trans hsub)
            · exact Or.inr (Finset.disjoint_union_left.mp hdisj).1
          · by_cases h2 : B = B₂
            · rw [h2]
              rcases hrc (B₁ ∪ B₂) (mem_insert_self _ _) with hsub | hdisj
              · exact Or.inl (Finset.subset_union_right.trans hsub)
              · exact Or.inr (Finset.disjoint_union_left.mp hdisj).2
            · exact hrc B (mem_insert_of_mem (mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hBP⟩⟩))
      calc
        ∑ e ∈ L, (S.filter (Respects (contract P hP e))).card
            = ∑ e ∈ L, ∑ A ∈ S.filter (Respects P),
                if e ∉ cutEdges G A then 1 else 0 := by
              refine sum_congr rfl (fun e he => ?_)
              rw [sum_boole, Nat.cast_id]
              congr 1; ext A
              simp only [mem_filter]
              constructor
              · rintro ⟨hAS, hrc⟩
                have hres := hsub_each e he A hAS hrc
                exact ⟨⟨hAS, hres⟩, (respects_contract_iff hP hres he).mp hrc⟩
              · rintro ⟨⟨hAS, hres⟩, hnc⟩
                exact ⟨hAS, (respects_contract_iff hP hres he).mpr hnc⟩
        _ = ∑ A ∈ S.filter (Respects P), ∑ e ∈ L, if e ∉ cutEdges G A then 1 else 0 := sum_comm
        _ = ∑ A ∈ S.filter (Respects P), (L.filter (fun e => e ∉ cutEdges G A)).card := by
              refine sum_congr rfl (fun A _ => ?_); rw [sum_boole, Nat.cast_id]
    have hLc_lt : c < L.card := by
      have : (k + 1) * lam ≤ (k + d + 1) * lam := Nat.mul_le_mul_right lam (by omega)
      omega
    have hfiber_ge : ∀ A ∈ S.filter (Respects P),
        L.card - c ≤ (L.filter (fun e => e ∉ cutEdges G A)).card := by
      intro A hA
      have hAS := (mem_filter.mp hA).1
      have hres := (mem_filter.mp hA).2
      have hAc : (cutEdges G A).ncard ≤ c := (mem_filter.mp hAS).2
      have hpart := Finset.card_filter_add_card_filter_not (s := L) (p := fun e => e ∈ cutEdges G A)
      have hcut_eq : (L.filter (fun e => e ∈ cutEdges G A)).card = (cutEdges G A).ncard := by
        have hset : (L.filter (fun e => e ∈ cutEdges G A) : Set (Sym2 (Fin n))) = cutEdges G A := by
          ext e; simp only [Finset.mem_coe, mem_filter]
          exact ⟨fun h => h.2, fun he => ⟨cutEdges_subset_liveEdges hres he, he⟩⟩
        have := congrArg Set.ncard hset
        rwa [Set.ncard_coe_finset] at this
      omega
    have hsum_ge_nat : (S.filter (Respects P)).card * (L.card - c) ≤
        ∑ e ∈ L, (S.filter (Respects (contract P hP e))).card := by
      rw [hswap]
      calc
        (S.filter (Respects P)).card * (L.card - c)
            = ∑ _A ∈ S.filter (Respects P), (L.card - c) := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ A ∈ S.filter (Respects P), (L.filter (fun e => e ∉ cutEdges G A)).card :=
            sum_le_sum hfiber_ge
    have hsum_ge : ((S.filter (Respects P)).card : ℚ) * ((L.card : ℚ) - (c : ℚ)) ≤
        ∑ e ∈ L, ((S.filter (Respects (contract P hP e))).card : ℚ) := by
      have hq : (((S.filter (Respects P)).card * (L.card - c) : ℕ) : ℚ) ≤
          ((∑ e ∈ L, (S.filter (Respects (contract P hP e))).card : ℕ) : ℚ) := by
        exact_mod_cast hsum_ge_nat
      push_cast [Nat.cast_sub (le_of_lt hLc_lt)] at hq
      exact hq
    -- Compare `(L.card - c) / L.card ≥ 1 - 2c / ((k + 1 + d) * lam)`.
    have hfac_le : 1 - (2 * c : ℚ) / (((k + 1 + d) * lam : ℕ) : ℚ) ≤
        ((L.card : ℚ) - (c : ℚ)) / (L.card : ℚ) := by
      have hden1 : (0 : ℚ) < (((k + 1 + d) * lam : ℕ) : ℚ) := by positivity
      have h2Lq : (((k + 1 + d) * lam : ℕ) : ℚ) ≤ 2 * (L.card : ℚ) := by
        have h' : (k + 1 + d) * lam ≤ 2 * L.card := by
          rwa [show k + 1 + d = k + d + 1 by omega]
        exact_mod_cast h'
      have hc_div : (c : ℚ) / (L.card : ℚ) ≤ (2 * c : ℚ) / (((k + 1 + d) * lam : ℕ) : ℚ) := by
        rw [div_le_div_iff₀ hLpos hden1]
        have hc0 : (0 : ℚ) ≤ (c : ℚ) := by positivity
        nlinarith
      have hsub_div : ((L.card : ℚ) - (c : ℚ)) / (L.card : ℚ) = 1 - (c : ℚ) / (L.card : ℚ) := by
        field_simp
      linarith
    rw [prod_range_succ]
    calc
      prodD * (1 - (2 * c : ℚ) / (((k + 1 + d) * lam : ℕ) : ℚ)) * ((S.filter (Respects P)).card : ℚ)
          = prodD * ((S.filter (Respects P)).card : ℚ) *
              (1 - (2 * c : ℚ) / (((k + 1 + d) * lam : ℕ) : ℚ)) := by ring
      _ ≤ prodD * ((S.filter (Respects P)).card : ℚ) * (((L.card : ℚ) - (c : ℚ)) / (L.card : ℚ)) := by
            refine mul_le_mul_of_nonneg_left hfac_le (mul_nonneg hprodD_nonneg (by positivity))
      _ = (prodD * (((S.filter (Respects P)).card : ℚ) * ((L.card : ℚ) - (c : ℚ)))) / (L.card : ℚ) := by
            ring
      _ ≤ (prodD * (∑ e ∈ L, ((S.filter (Respects (contract P hP e))).card : ℚ))) / (L.card : ℚ) := by
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_ge hprodD_nonneg) (le_of_lt hLpos)
      _ ≤ ((L.card : ℚ) * ((2 ^ (k - 1) - 1 : ℕ) : ℚ)) / (L.card : ℚ) := by
            exact div_le_div_of_nonneg_right hsum_ih (le_of_lt hLpos)
      _ = ((2 ^ (k - 1) - 1 : ℕ) : ℚ) := by field_simp

/-- Karger's sharp cut-counting inequality in exact `ℕ` form: for every `lam`-edge-connected
graph `G` on `Fin n` (`2 ≤ n`, `1 ≤ lam`) and every `c ≥ lam`,
`2 ^ lam * (cutCountLe G hn c) ^ lam ≤ n ^ (2 * c)`. -/
theorem karger_cut_count_pow {n lam c : ℕ} (hn2 : 2 ≤ n) (hlam : 1 ≤ lam)
    {G : SimpleGraph (Fin n)} (hec : IsEdgeConnected G lam) (hc : lam ≤ c) :
    2 ^ lam * (cutCountLe G (by omega) c) ^ lam ≤ n ^ (2 * c) := by
  have hn1 : 1 ≤ n := by omega
  let m := (2 * c) / lam
  let b := (2 * c) % lam
  have hmb : 2 * c = m * lam + b := by
    have := (Nat.div_add_mod (2 * c) lam).symm
    rw [Nat.mul_comm lam] at this
    exact this
  have hb_lt : b < lam := Nat.mod_lt (2 * c) (by omega)
  have hm2 : 2 ≤ m := by
    have : 2 * lam ≤ 2 * c := by omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  by_cases hmn : m + 1 ≤ n
  · -- Contraction from the discrete partition `P₀` (`n` singletons) down to `k = m + 1` blocks.
    let k := m + 1
    let d := n - k
    let P₀ : Finset (Finset (Fin n)) := univ.image (fun x : Fin n => ({x} : Finset (Fin n)))
    have hP₀ : IsPartition P₀ := by
      refine ⟨?_, ?_, ?_⟩
      · intro B hB
        obtain ⟨x, _, rfl⟩ := mem_image.mp hB
        exact singleton_nonempty x
      · intro B₁ hB₁ B₂ hB₂ hne
        obtain ⟨x₁, _, rfl⟩ := mem_image.mp hB₁
        obtain ⟨x₂, _, rfl⟩ := mem_image.mp hB₂
        have hx : x₁ ≠ x₂ := fun h => hne (by rw [h])
        exact Finset.disjoint_singleton.mpr hx
      · intro x
        exact ⟨{x}, mem_image.mpr ⟨x, mem_univ x, rfl⟩, mem_singleton_self x⟩
    have hP₀_card : P₀.card = n := by
      rw [card_image_of_injective _ (fun _ _ h => singleton_injective h), card_univ, Fintype.card_fin]
    have hres₀ : ∀ A : Finset (Fin n), Respects P₀ A := by
      intro A B hB
      obtain ⟨x, _, rfl⟩ := mem_image.mp hB
      by_cases hx : x ∈ A
      · exact Or.inl (singleton_subset_iff.mpr hx)
      · exact Or.inr (Finset.disjoint_singleton_left.mpr hx)
    have hfilt₀ : ((canonCuts hn1).filter (fun A => (cutEdges G A).ncard ≤ c)).filter (Respects P₀) =
        (canonCuts hn1).filter (fun A => (cutEdges G A).ncard ≤ c) :=
      Finset.filter_true_of_mem (fun A _ => hres₀ A)
    have hck : 2 * c < (k + 1) * lam := by
      have : (m + 1) * lam = m * lam + lam := by ring
      have : (k + 1) * lam = m * lam + 2 * lam := by dsimp [k]; ring
      omega
    have hkarger := karger_count_ind hn1 hlam hec (by omega : 2 ≤ k) hck d P₀ hP₀
      (by rw [hP₀_card]; omega)
    rw [hfilt₀] at hkarger
    change (∏ j ∈ range d, (1 - (2 * c : ℚ) / (((k + 1 + j) * lam : ℕ) : ℚ))) *
        (cutCountLe G hn1 c : ℚ) ≤ ((2 ^ (k - 1) - 1 : ℕ) : ℚ) at hkarger
    -- Lower-bound the `lam`-th power of the contraction product.
    let Pprod : ℚ := ∏ j ∈ range d, (1 - (2 * c : ℚ) / (((k + 1 + j) * lam : ℕ) : ℚ))
    have hPprod_nonneg : 0 ≤ Pprod := by
      refine rat_prod_nonneg _ _ (fun j _ => ?_)
      have hden_pos : (0 : ℚ) < (((k + 1 + j) * lam : ℕ) : ℚ) := by positivity
      have hnum_le : (2 * c : ℚ) ≤ (((k + 1 + j) * lam : ℕ) : ℚ) := by
        have : 2 * c ≤ (k + 1 + j) * lam := by
          have := Nat.mul_le_mul_right lam (show k + 1 ≤ k + 1 + j by omega); omega
        exact_mod_cast this
      linarith [(div_le_one hden_pos).mpr hnum_le]
    have hterm_pow : ∀ j ∈ range d,
        (((j + 2 : ℚ) / (m + j + 2 : ℚ)) ^ lam) * (((j + 1 : ℚ) / (j + 2 : ℚ)) ^ b) ≤
          (1 - (2 * c : ℚ) / (((k + 1 + j) * lam : ℕ) : ℚ)) ^ lam := by
      intro j _
      have hnum_eq : 1 - (2 * c : ℚ) / (((k + 1 + j) * lam : ℕ) : ℚ) =
          ((j + 2 : ℚ) / (m + j + 2 : ℚ)) * (((lam * (j + 2) - b : ℕ) : ℚ) / ((lam * (j + 2) : ℕ) : ℚ)) := by
        have h1 : (k + 1 + j) * lam = (m + j + 2) * lam := by dsimp [k]; ring
        have hbl : b ≤ lam * (j + 2) := by
          have : lam * 1 ≤ lam * (j + 2) := Nat.mul_le_mul_left lam (by omega); omega
        rw [h1]
        have hd1 : ((m + j + 2 : ℚ)) ≠ 0 := by positivity
        have hd2 : ((lam : ℚ)) ≠ 0 := by positivity
        have hd3 : ((j + 2 : ℚ)) ≠ 0 := by positivity
        have h2c : (2 * c : ℚ) = (m : ℚ) * (lam : ℚ) + (b : ℚ) := by exact_mod_cast hmb
        rw [Nat.cast_sub hbl]
        push_cast
        rw [h2c]
        field_simp
        ring
      rw [hnum_eq, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hamgm : (lam ^ lam * (j + 2) ^ (lam - b) * (j + 1) ^ b : ℚ) ≤
          (((lam * (j + 2) - b : ℕ) : ℚ) ^ lam) := by
        have hnat := weighted_amgm_nat hlam (show 2 ≤ j + 2 by omega) (le_of_lt hb_lt)
        simpa [show j + 2 - 1 = j + 1 by omega] using (Nat.cast_le (α := ℚ)).mpr hnat
      have hden_pos : (0 : ℚ) < ((lam * (j + 2) : ℕ) : ℚ) ^ lam := by positivity
      have hsplit_pow : ((j + 2 : ℚ) ^ lam) = (j + 2 : ℚ) ^ (lam - b) * (j + 2 : ℚ) ^ b := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hb_lt)]
      rw [div_pow, div_pow, le_div_iff₀ hden_pos]
      have hlhs : (j + 1 : ℚ) ^ b / (j + 2 : ℚ) ^ b * ((lam * (j + 2) : ℕ) : ℚ) ^ lam =
          lam ^ lam * (j + 2) ^ (lam - b) * (j + 1) ^ b := by
        push_cast
        rw [mul_pow, hsplit_pow]
        have hne : (j + 2 : ℚ) ^ b ≠ 0 := by positivity
        field_simp
      rw [hlhs]
      exact hamgm
    have hprod_pow_ge :
        (((((m + 1).factorial : ℕ) : ℚ) ^ lam) / ((n : ℚ) ^ (2 * c))) ≤ Pprod ^ lam := by
      have h1 : (∏ j ∈ range d, (((j + 2 : ℚ) / (m + j + 2 : ℚ)) ^ lam *
            ((j + 1 : ℚ) / (j + 2 : ℚ)) ^ b)) ≤ Pprod ^ lam := by
        rw [show Pprod ^ lam = ∏ j ∈ range d, (1 - (2 * c : ℚ) / (((k + 1 + j) * lam : ℕ) : ℚ)) ^ lam
            from (Finset.prod_pow _ _ _).symm]
        exact rat_prod_le_prod _ _ _ (fun j _ => by positivity) hterm_pow
      rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow,
        prod_shift_ratio m d, prod_telescope_inv d] at h1
      have hmd1 : m + d + 1 = n := by dsimp [d, k]; omega
      have hd1 : d + 1 = n - m := by dsimp [d, k]; omega
      rw [hmd1] at h1
      -- Compare `((m+1)! * (d+1)!) / n! ≥ (m+1)! / n^m` and `1 / (d+1) ≥ 1 / n`.
      have hfact_le : ((n.factorial : ℕ) : ℚ) ≤ (((d + 1).factorial : ℕ) : ℚ) * (n : ℚ) ^ m := by
        have hnat := fact_le_sub_fact_mul_pow n m (by omega)
        rw [← hd1] at hnat
        exact_mod_cast hnat
      have hratio1 : (((m + 1).factorial : ℕ) : ℚ) / (n : ℚ) ^ m ≤
          (((m + 1).factorial * (d + 1).factorial : ℕ) : ℚ) / (n.factorial : ℚ) := by
        rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast Nat.factorial_pos n)]
        push_cast
        nlinarith [show (0 : ℚ) ≤ (((m + 1).factorial : ℕ) : ℚ) by positivity]
      have hratio2 : (1 : ℚ) / (n : ℚ) ≤ (1 : ℚ) / (d + 1 : ℚ) := by
        have hle_dn : (d + 1 : ℚ) ≤ (n : ℚ) := by
          have : d + 1 ≤ n := by omega
          exact_mod_cast this
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hle_dn
      have hcomb : ((((m + 1).factorial : ℕ) : ℚ) / (n : ℚ) ^ m) ^ lam * ((1 : ℚ) / (n : ℚ)) ^ b ≤
          ((((m + 1).factorial * (d + 1).factorial : ℕ) : ℚ) / (n.factorial : ℚ)) ^ lam *
            ((1 : ℚ) / (d + 1 : ℚ)) ^ b := by
        refine mul_le_mul (pow_le_pow_left₀ (by positivity) hratio1 lam)
          (pow_le_pow_left₀ (by positivity) hratio2 b) (by positivity) (by positivity)
      have hsimp : ((((m + 1).factorial : ℕ) : ℚ) / (n : ℚ) ^ m) ^ lam * ((1 : ℚ) / (n : ℚ)) ^ b =
          ((((m + 1).factorial : ℕ) : ℚ) ^ lam) / ((n : ℚ) ^ (2 * c)) := by
        rw [div_pow, div_pow, one_pow, ← pow_mul, hmb, pow_add]
        have hne1 : (n : ℚ) ^ (m * lam) ≠ 0 := by positivity
        have hne2 : (n : ℚ) ^ b ≠ 0 := by positivity
        field_simp
      rw [hsimp] at hcomb
      exact hcomb.trans h1
    -- Combine with `hkarger` and `2 * (2^m - 1) ≤ (m + 1)!`.
    have hpow_karger : Pprod ^ lam * (cutCountLe G hn1 c : ℚ) ^ lam ≤
        ((2 ^ m - 1 : ℕ) : ℚ) ^ lam := by
      have hk' : Pprod * (cutCountLe G hn1 c : ℚ) ≤ ((2 ^ m - 1 : ℕ) : ℚ) := by
        have hksub : k - 1 = m := rfl
        rw [hksub] at hkarger
        exact hkarger
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg hPprod_nonneg (by positivity)) hk' lam
    have hfact2 : (2 : ℚ) ^ lam * ((2 ^ m - 1 : ℕ) : ℚ) ^ lam ≤ (((m + 1).factorial : ℕ) : ℚ) ^ lam := by
      rw [← mul_pow]
      have hnat := two_pow_pred_le_half_fact m hm2
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hnat) lam
    have hchain : ((((m + 1).factorial : ℕ) : ℚ) ^ lam) / ((n : ℚ) ^ (2 * c)) *
        (2 : ℚ) ^ lam * (cutCountLe G hn1 c : ℚ) ^ lam ≤ (((m + 1).factorial : ℕ) : ℚ) ^ lam := by
      calc
        ((((m + 1).factorial : ℕ) : ℚ) ^ lam) / ((n : ℚ) ^ (2 * c)) *
            (2 : ℚ) ^ lam * (cutCountLe G hn1 c : ℚ) ^ lam
            = ((((m + 1).factorial : ℕ) : ℚ) ^ lam) / ((n : ℚ) ^ (2 * c)) *
                ((2 : ℚ) ^ lam * (cutCountLe G hn1 c : ℚ) ^ lam) := by ring
        _ ≤ Pprod ^ lam * ((2 : ℚ) ^ lam * (cutCountLe G hn1 c : ℚ) ^ lam) :=
              mul_le_mul_of_nonneg_right hprod_pow_ge (by positivity)
        _ = (2 : ℚ) ^ lam * (Pprod ^ lam * (cutCountLe G hn1 c : ℚ) ^ lam) := by ring
        _ ≤ (2 : ℚ) ^ lam * ((2 ^ m - 1 : ℕ) : ℚ) ^ lam :=
              mul_le_mul_of_nonneg_left hpow_karger (by positivity)
        _ ≤ (((m + 1).factorial : ℕ) : ℚ) ^ lam := hfact2
    have hfact_pos : (0 : ℚ) < (((m + 1).factorial : ℕ) : ℚ) ^ lam := by
      have : 0 < (m + 1).factorial := Nat.factorial_pos _
      positivity
    have hn_pos : (0 : ℚ) < (n : ℚ) ^ (2 * c) := by positivity
    have hrat_final : (2 : ℚ) ^ lam * (cutCountLe G hn1 c : ℚ) ^ lam ≤ (n : ℚ) ^ (2 * c) := by
      have h1 : (((m + 1).factorial : ℕ) : ℚ) ^ lam *
          ((2 : ℚ) ^ lam * (cutCountLe G hn1 c : ℚ) ^ lam / (n : ℚ) ^ (2 * c)) ≤
          (((m + 1).factorial : ℕ) : ℚ) ^ lam * 1 := by
        linarith [show ((((m + 1).factorial : ℕ) : ℚ) ^ lam) / ((n : ℚ) ^ (2 * c)) *
            (2 : ℚ) ^ lam * (cutCountLe G hn1 c : ℚ) ^ lam =
            (((m + 1).factorial : ℕ) : ℚ) ^ lam *
              ((2 : ℚ) ^ lam * (cutCountLe G hn1 c : ℚ) ^ lam / (n : ℚ) ^ (2 * c)) by ring]
      have h2 := le_of_mul_le_mul_left h1 hfact_pos
      exact (div_le_one hn_pos).mp h2
    exact_mod_cast hrat_final
  · -- Large-cut regime `n ≤ m`: total number of canonical cuts is `< 2^(n - 1)`, so `2 * N(c) ≤ n^n`.
    have hnm : n ≤ m := by omega
    have hcc_le : cutCountLe G hn1 c ≤ 2 ^ (n - 1) := by
      unfold cutCountLe
      have hsub : (canonCuts hn1).filter (fun A => (cutEdges G A).ncard ≤ c) ⊆
          (univ.erase (⟨0, hn1⟩ : Fin n)).powerset.image (insert (⟨0, hn1⟩ : Fin n)) := by
        intro A hA
        have hAc := (mem_filter.mp hA).1
        have h0A : (⟨0, hn1⟩ : Fin n) ∈ A := (mem_filter.mp hAc).2.1
        refine mem_image.mpr ⟨A.erase ⟨0, hn1⟩, mem_powerset.mpr ?_, insert_erase h0A⟩
        intro x hx
        exact mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ x⟩
      calc
        ((canonCuts hn1).filter (fun A => (cutEdges G A).ncard ≤ c)).card
            ≤ ((univ.erase (⟨0, hn1⟩ : Fin n)).powerset.image (insert (⟨0, hn1⟩ : Fin n))).card :=
              card_le_card hsub
        _ ≤ ((univ.erase (⟨0, hn1⟩ : Fin n)).powerset).card := card_image_le
        _ = 2 ^ (n - 1) := by
              rw [card_powerset, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    have h2N : 2 * cutCountLe G hn1 c ≤ n ^ n := by
      calc
        2 * cutCountLe G hn1 c ≤ 2 * 2 ^ (n - 1) := Nat.mul_le_mul_left 2 hcc_le
        _ = 2 ^ n := by rw [← pow_succ', show n - 1 + 1 = n by omega]
        _ ≤ n ^ n := Nat.pow_le_pow_left hn2 n
    calc
      2 ^ lam * (cutCountLe G hn1 c) ^ lam = (2 * cutCountLe G hn1 c) ^ lam := (mul_pow _ _ _).symm
      _ ≤ (n ^ n) ^ lam := Nat.pow_le_pow_left h2N lam
      _ = n ^ (n * lam) := (pow_mul n n lam).symm
      _ ≤ n ^ (2 * c) := Nat.pow_le_pow_right (by omega) (by
          have : n * lam ≤ m * lam := Nat.mul_le_mul_right lam hnm
          omega)

/-! ### Part 3: Summation by parts & universal logarithmic edge-connectivity bound -/

private lemma cut_avoiding_subgraphs_card {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    {F : SimpleGraph (Fin n) | F ≤ G ∧ ∀ x ∈ A, ∀ y ∈ Aᶜ, ¬ F.Adj x y}.ncard =
      2 ^ (G.edgeSet.ncard - (cutEdges G A).ncard) := by
  let restE := G.edgeSet \ cutEdges G A
  have hrest_card : restE.ncard = G.edgeSet.ncard - (cutEdges G A).ncard :=
    Set.ncard_sdiff (fun _ he => he.1) (Set.toFinite _)
  have hbij : {F : SimpleGraph (Fin n) | F ≤ G ∧ ∀ x ∈ A, ∀ y ∈ Aᶜ, ¬ F.Adj x y}.ncard =
      restE.powerset.ncard := by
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
      exact (hs hmem).2 ⟨(hs hmem).1, ⟨x, hx, Sym2.mem_mk_left _ _⟩, ⟨y, hy, Sym2.mem_mk_right _ _⟩⟩
  rw [hbij, Set.ncard_powerset, hrest_card]

private lemma disconn_le_sum_canonCuts {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) :
    ((2 ^ G.edgeSet.ncard - connectingCount G : ℕ) : ℚ) / (2 ^ G.edgeSet.ncard : ℚ) ≤
      ∑ A ∈ canonCuts hn, (1 : ℚ) / (2 ^ (cutEdges G A).ncard : ℚ) := by
  let m := G.edgeSet.ncard
  let Conn := {F : SimpleGraph (Fin n) | F ≤ G ∧ F.Connected}
  let Disconn := {F : SimpleGraph (Fin n) | F ≤ G ∧ ¬ F.Connected}
  have hpart : Conn.ncard + Disconn.ncard = 2 ^ m := by
    have hdisj : Disjoint Conn Disconn := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
    have hunion : Conn ∪ Disconn = {F : SimpleGraph (Fin n) | F ≤ G} := by
      ext F; simp only [Conn, Disconn, Set.mem_union, Set.mem_ofPred_eq]; tauto
    rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion, all_subgraphs_card]
  have hdis_eq : 2 ^ m - connectingCount G = Disconn.ncard := by
    change 2 ^ m - Conn.ncard = Disconn.ncard; omega
  rw [hdis_eq]
  let Bad (A : Finset (Fin n)) :=
    {F : SimpleGraph (Fin n) | F ≤ G ∧ ∀ x ∈ A, ∀ y ∈ Aᶜ, ¬ F.Adj x y}
  have hcov : Disconn ⊆ ⋃ A ∈ canonCuts hn, Bad A := by
    intro F ⟨hFG, hFnc⟩
    let v₀ : Fin n := ⟨0, hn⟩
    let A : Finset (Fin n) := univ.filter (fun x => F.Reachable v₀ x)
    have h0A : v₀ ∈ A := mem_filter.mpr ⟨mem_univ v₀, Reachable.refl v₀⟩
    have hAnu : A ≠ univ := by
      intro hAu
      apply hFnc
      refine (connected_iff_exists_forall_reachable F).mpr ⟨v₀, fun x => ?_⟩
      exact (mem_filter.mp (hAu ▸ mem_univ x)).2
    refine Set.mem_biUnion (mem_filter.mpr ⟨mem_univ A, h0A, hAnu⟩) ⟨hFG, ?_⟩
    intro x hx y hy hxy
    have hrx : F.Reachable v₀ x := (mem_filter.mp hx).2
    exact (mem_compl.mp hy) (mem_filter.mpr ⟨mem_univ y, hrx.trans hxy.reachable⟩)
  have hsum_nat : Disconn.ncard ≤ ∑ A ∈ canonCuts hn, 2 ^ (m - (cutEdges G A).ncard) := by
    calc
      Disconn.ncard ≤ (⋃ A ∈ canonCuts hn, Bad A).ncard := Set.ncard_le_ncard hcov (Set.toFinite _)
      _ ≤ ∑ A ∈ canonCuts hn, (Bad A).ncard := by
        induction (canonCuts hn) using Finset.induction_on with
        | empty => simp
        | @insert A S hA ih =>
          rw [Finset.set_biUnion_insert, sum_insert hA]
          exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
      _ = ∑ A ∈ canonCuts hn, 2 ^ (m - (cutEdges G A).ncard) :=
        sum_congr rfl (fun A _ => cut_avoiding_subgraphs_card G A)
  have hsum_q : (Disconn.ncard : ℚ) ≤ ∑ A ∈ canonCuts hn, ((2 ^ (m - (cutEdges G A).ncard) : ℕ) : ℚ) := by
    exact_mod_cast hsum_nat
  have h2m_pos : (0 : ℚ) < (2 ^ m : ℚ) := by positivity
  rw [div_le_iff₀ h2m_pos, Finset.sum_mul]
  refine hsum_q.trans (le_of_eq ?_)
  refine sum_congr rfl (fun A _ => ?_)
  have hle : (cutEdges G A).ncard ≤ m :=
    Set.ncard_le_ncard (fun _ he => he.1) (Set.toFinite _)
  have hpow : (2 ^ m : ℚ) = (2 ^ (m - (cutEdges G A).ncard) : ℚ) * (2 ^ (cutEdges G A).ncard : ℚ) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hpow]
  have hne : (2 ^ (cutEdges G A).ncard : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- Quantitative disconnection-probability upper bound from edge-connectivity:
for every `lam`-edge-connected graph `G` on `Fin n` (`2 ≤ n`, `1 ≤ lam`) with `n ^ 2 < 2 ^ lam`,
`4 * (2 ^ lam - n ^ 2) * (2 ^ |E(G)| - connectingCount G) ≤ lam * n ^ 2 * 2 ^ |E(G)|`. -/
theorem edge_conn_disconn_bound {n lam : ℕ} (hn2 : 2 ≤ n) (hlam : 1 ≤ lam)
    {G : SimpleGraph (Fin n)} (hec : IsEdgeConnected G lam) (hpow : n ^ 2 < 2 ^ lam) :
    4 * (2 ^ lam - n ^ 2) * (2 ^ G.edgeSet.ncard - connectingCount G) ≤
      lam * n ^ 2 * 2 ^ G.edgeSet.ncard := by
  have hn1 : 1 ≤ n := by omega
  have hlam3 : 3 ≤ lam := by
    by_contra hlt
    have h4 : 4 ≤ n ^ 2 := by nlinarith
    have hle4 : 2 ^ lam ≤ 4 := by
      have : lam ≤ 2 := by omega
      calc 2 ^ lam ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) this
        _ = 4 := by decide
    omega
  let M := G.edgeSet.ncard
  have hlam_le_M : lam ≤ M := by
    let A : Finset (Fin n) := {⟨0, hn1⟩}
    have hAne : A.Nonempty := singleton_nonempty _
    have hAnu : A ≠ univ := by
      intro hAu
      have hcard := congrArg Finset.card hAu
      rw [card_singleton, card_univ, Fintype.card_fin] at hcard
      omega
    exact (hec A hAne hAnu).trans (Set.ncard_le_ncard (fun _ he => he.1) (Set.toFinite _))
  -- Group `canonCuts` by exact cut size `c ∈ [lam, M]`.
  let K := M - lam
  have hM_eq : lam + K = M := by omega
  let N : ℕ → ℚ := fun j => (cutCountLe G hn1 (lam + j) : ℚ)
  let exactC : ℕ → ℕ := fun j =>
    ((canonCuts hn1).filter (fun A => (cutEdges G A).ncard = lam + j)).card
  have hexact_sum : ∑ A ∈ canonCuts hn1, (1 : ℚ) / (2 ^ (cutEdges G A).ncard : ℚ) =
      ∑ j ∈ range (K + 1), (exactC j : ℚ) / (2 ^ (lam + j) : ℚ) := by
    have hmap : ∀ A ∈ canonCuts hn1, (cutEdges G A).ncard - lam ∈ range (K + 1) := by
      intro A hA
      have hleM : (cutEdges G A).ncard ≤ M := Set.ncard_le_ncard (fun _ he => he.1) (Set.toFinite _)
      rw [mem_range]; omega
    have hfib := Finset.sum_fiberwise_of_maps_to (s := canonCuts hn1) (t := range (K + 1))
      (g := fun A => (cutEdges G A).ncard - lam)
      (f := fun A => (1 : ℚ) / (2 ^ (cutEdges G A).ncard : ℚ)) hmap
    rw [← hfib]
    refine sum_congr rfl (fun j _ => ?_)
    have hfilt_eq : (canonCuts hn1).filter (fun A => (cutEdges G A).ncard - lam = j) =
        (canonCuts hn1).filter (fun A => (cutEdges G A).ncard = lam + j) := by
      ext A; simp only [mem_filter]
      refine and_congr_right (fun hA => ?_)
      have hge : lam ≤ (cutEdges G A).ncard :=
        hec A ⟨⟨0, hn1⟩, (mem_filter.mp hA).2.1⟩ (mem_filter.mp hA).2.2
      omega
    rw [hfilt_eq]
    have hconst : ∑ A ∈ (canonCuts hn1).filter (fun A => (cutEdges G A).ncard = lam + j),
        (1 : ℚ) / (2 ^ (cutEdges G A).ncard : ℚ) =
        ∑ _A ∈ (canonCuts hn1).filter (fun A => (cutEdges G A).ncard = lam + j),
          (1 : ℚ) / (2 ^ (lam + j) : ℚ) :=
      sum_congr rfl (fun A hA => by rw [(mem_filter.mp hA).2])
    rw [hconst, sum_const, nsmul_eq_mul, mul_one_div]
  -- Telescoping difference identity for `exactC j`.
  have hexact0 : (exactC 0 : ℚ) = N 0 := by
    have hset : (canonCuts hn1).filter (fun A => (cutEdges G A).ncard = lam) =
        (canonCuts hn1).filter (fun A => (cutEdges G A).ncard ≤ lam) := by
      ext A; simp only [mem_filter]
      refine and_congr_right (fun hA => ?_)
      have hge : lam ≤ (cutEdges G A).ncard :=
        hec A ⟨⟨0, hn1⟩, (mem_filter.mp hA).2.1⟩ (mem_filter.mp hA).2.2
      omega
    simp [exactC, N, cutCountLe, hset]
  have hexact_succ : ∀ j : ℕ, (exactC (j + 1) : ℚ) = N (j + 1) - N j := by
    intro j
    have hpart : cutCountLe G hn1 (lam + (j + 1)) = cutCountLe G hn1 (lam + j) + exactC (j + 1) := by
      unfold cutCountLe exactC
      rw [← card_union_of_disjoint]
      · congr 1; ext A; simp only [mem_union, mem_filter]
        constructor
        · intro ⟨hA, hle⟩
          by_cases h : (cutEdges G A).ncard ≤ lam + j
          · exact Or.inl ⟨hA, h⟩
          · exact Or.inr ⟨hA, by omega⟩
        · rintro (⟨hA, h⟩ | ⟨hA, h⟩) <;> exact ⟨hA, by omega⟩
      · rw [Finset.disjoint_left]
        intro A h1 h2
        have := (mem_filter.mp h1).2
        have := (mem_filter.mp h2).2
        omega
    have hq : N (j + 1) = N j + (exactC (j + 1) : ℚ) := by
      dsimp [N]; exact_mod_cast hpart
    linarith
  -- Summation by parts: `∑_{j=0}^K exactC j / 2^(lam+j) = N K / 2^(lam+K) + (1/2) * ∑_{j=0}^{K-1} N j / 2^(lam+j)`.
  have hsbp : ∀ t : ℕ,
      ∑ j ∈ range (t + 1), (exactC j : ℚ) / (2 ^ (lam + j) : ℚ) =
        N t / (2 ^ (lam + t) : ℚ) +
          (1 / 2 : ℚ) * ∑ j ∈ range t, N j / (2 ^ (lam + j) : ℚ) := by
    intro t
    induction t with
    | zero => simp [hexact0]
    | succ t ih =>
      rw [sum_range_succ, ih, sum_range_succ, hexact_succ t]
      have hpow_succ : (2 ^ (lam + (t + 1)) : ℚ) = 2 * (2 ^ (lam + t) : ℚ) := by
        rw [show lam + (t + 1) = (lam + t) + 1 by omega, pow_succ']
      rw [hpow_succ]
      have hne : (2 ^ (lam + t) : ℚ) ≠ 0 := by positivity
      field_simp
      ring
  -- Rational contraction ratio `r = 1 - (2^lam - n^2) / (lam * 2^lam)`.
  let r : ℚ := 1 - ((2 ^ lam - n ^ 2 : ℕ) : ℚ) / ((lam * 2 ^ lam : ℕ) : ℚ)
  have hr_ge_half : (1 / 2 : ℚ) ≤ r := by
    have hden_pos : (0 : ℚ) < ((lam * 2 ^ lam : ℕ) : ℚ) := by positivity
    have hle : ((2 ^ lam - n ^ 2 : ℕ) : ℚ) / ((lam * 2 ^ lam : ℕ) : ℚ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℚ) < 2)]
      have hnat : (2 ^ lam - n ^ 2) * 2 ≤ lam * 2 ^ lam := by
        have h1 : 2 ^ lam - n ^ 2 ≤ 2 ^ lam := Nat.sub_le _ _
        have h2 : 2 * 2 ^ lam ≤ lam * 2 ^ lam := Nat.mul_le_mul_right _ (by omega)
        omega
      have hq : ((2 ^ lam - n ^ 2 : ℕ) : ℚ) * 2 ≤ ((lam * 2 ^ lam : ℕ) : ℚ) := by exact_mod_cast hnat
      linarith
    linarith
  have hr_lt_one : r < 1 := by
    have hnum_pos : (0 : ℚ) < ((2 ^ lam - n ^ 2 : ℕ) : ℚ) := by
      have : 0 < 2 ^ lam - n ^ 2 := by omega
      exact_mod_cast this
    have hden_pos : (0 : ℚ) < ((lam * 2 ^ lam : ℕ) : ℚ) := by positivity
    have : (0 : ℚ) < ((2 ^ lam - n ^ 2 : ℕ) : ℚ) / ((lam * 2 ^ lam : ℕ) : ℚ) :=
      div_pos hnum_pos hden_pos
    linarith
  have hr_pow : ((n ^ 2 : ℕ) : ℚ) / (2 ^ lam : ℚ) ≤ r ^ lam := by
    let x : ℚ := ((2 ^ lam - n ^ 2 : ℕ) : ℚ) / ((lam * 2 ^ lam : ℕ) : ℚ)
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 := by
      have h1 : 1 - x = r := rfl
      linarith
    have hbern := bernoulli_sub_rat hx0 hx1 lam
    have hlin : 1 - (lam : ℚ) * x = ((n ^ 2 : ℕ) : ℚ) / (2 ^ lam : ℚ) := by
      dsimp [x]
      rw [Nat.cast_sub (le_of_lt hpow)]
      push_cast
      have hne1 : (lam : ℚ) ≠ 0 := by positivity
      have hne2 : (2 : ℚ) ^ lam ≠ 0 := by positivity
      field_simp
      ring
    rwa [hlin] at hbern
  -- Pointwise geometric bound `N j / 2^(lam+j) ≤ (n^2 / (2 * 2^lam)) * r^j`.
  have hNj_le : ∀ j : ℕ, N j / (2 ^ (lam + j) : ℚ) ≤
      (((n ^ 2 : ℕ) : ℚ) / (2 * (2 ^ lam : ℚ))) * r ^ j := by
    intro j
    have hkar : (2 : ℚ) ^ lam * (N j) ^ lam ≤ ((n : ℚ) ^ (2 * (lam + j))) := by
      have hnat := karger_cut_count_pow hn2 hlam hec (show lam ≤ lam + j by omega)
      dsimp [N]
      exact_mod_cast hnat
    have hpow_le : (N j / (2 ^ (lam + j) : ℚ)) ^ lam ≤
        ((((n ^ 2 : ℕ) : ℚ) / (2 * (2 ^ lam : ℚ))) * r ^ j) ^ lam := by
      have h1 : (N j / (2 ^ (lam + j) : ℚ)) ^ lam ≤
          (((n ^ 2 : ℕ) : ℚ) / (2 * (2 ^ lam : ℚ))) ^ lam *
            (((n ^ 2 : ℕ) : ℚ) / (2 ^ lam : ℚ)) ^ j := by
        rw [div_pow, div_pow, div_pow]
        have hden : (0 : ℚ) < (2 ^ (lam + j) : ℚ) ^ lam := by positivity
        have h2a : (2 : ℚ) ^ (lam + j) = (2 : ℚ) ^ lam * (2 : ℚ) ^ j := pow_add 2 lam j
        have hna : ((n : ℚ) ^ (2 * (lam + j))) = ((n ^ 2 : ℕ) : ℚ) ^ lam * ((n ^ 2 : ℕ) : ℚ) ^ j := by
          push_cast; rw [mul_add, pow_add, pow_mul, pow_mul]
        have hkar' : (N j) ^ lam / (2 ^ (lam + j) : ℚ) ^ lam ≤
            ((n : ℚ) ^ (2 * (lam + j))) / ((2 : ℚ) ^ lam * (2 ^ (lam + j) : ℚ) ^ lam) := by
          rw [div_le_div_iff₀ hden (by positivity)]
          nlinarith
        refine hkar'.trans (le_of_eq ?_)
        rw [hna, h2a, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm j lam]
        have hne1 : (2 : ℚ) ^ lam ≠ 0 := by positivity
        have hne2 : (2 : ℚ) ^ (lam * lam) ≠ 0 := by positivity
        have hne3 : (2 : ℚ) ^ (lam * j) ≠ 0 := by positivity
        field_simp
        rw [← pow_mul]
      have h2 : (((n ^ 2 : ℕ) : ℚ) / (2 ^ lam : ℚ)) ^ j ≤ (r ^ lam) ^ j :=
        pow_le_pow_left₀ (by positivity) hr_pow j
      calc
        (N j / (2 ^ (lam + j) : ℚ)) ^ lam
            ≤ (((n ^ 2 : ℕ) : ℚ) / (2 * (2 ^ lam : ℚ))) ^ lam *
                (((n ^ 2 : ℕ) : ℚ) / (2 ^ lam : ℚ)) ^ j := h1
        _ ≤ (((n ^ 2 : ℕ) : ℚ) / (2 * (2 ^ lam : ℚ))) ^ lam * (r ^ lam) ^ j :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = ((((n ^ 2 : ℕ) : ℚ) / (2 * (2 ^ lam : ℚ))) * r ^ j) ^ lam := by
              rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm lam j]
    exact (pow_le_pow_iff_left₀ (by positivity) (by
      have hr0 : 0 ≤ r := by linarith
      positivity) (by omega : lam ≠ 0)).mp hpow_le
  -- Bound the summation-by-parts RHS by `lam * n^2 / (4 * (2^lam - n^2))`.
  have hmain_q : ((2 ^ M - connectingCount G : ℕ) : ℚ) / (2 ^ M : ℚ) ≤
      ((lam * n ^ 2 : ℕ) : ℚ) / (4 * ((2 ^ lam - n ^ 2 : ℕ) : ℚ)) := by
    have hdis := disconn_le_sum_canonCuts hn1 G
    rw [hexact_sum, hsbp K] at hdis
    have hsum_r : N K / (2 ^ (lam + K) : ℚ) +
        (1 / 2 : ℚ) * ∑ j ∈ range K, N j / (2 ^ (lam + j) : ℚ) ≤
        (((n ^ 2 : ℕ) : ℚ) / (2 * (2 ^ lam : ℚ))) *
          (r ^ K + (1 / 2 : ℚ) * ∑ j ∈ range K, r ^ j) := by
      have h1 := hNj_le K
      have h2 : ∑ j ∈ range K, N j / (2 ^ (lam + j) : ℚ) ≤
          ∑ j ∈ range K, (((n ^ 2 : ℕ) : ℚ) / (2 * (2 ^ lam : ℚ))) * r ^ j :=
        sum_le_sum (fun j _ => hNj_le j)
      rw [← Finset.mul_sum] at h2
      linarith
    have hgeom : r ^ K + (1 / 2 : ℚ) * ∑ j ∈ range K, r ^ j ≤ 1 / (2 * (1 - r)) := by
      have h1r : 0 < 1 - r := by linarith
      have hg := geom_sum_ident (r := r) K
      have hsum_eq : ∑ j ∈ range K, r ^ j = (1 - r ^ K) / (1 - r) :=
        eq_div_of_mul_eq (ne_of_gt h1r) (by linarith)
      rw [hsum_eq]
      have hdiff : 1 / (2 * (1 - r)) - (r ^ K + (1 / 2 : ℚ) * ((1 - r ^ K) / (1 - r))) =
          r ^ K * (2 * r - 1) / (2 * (1 - r)) := by
        field_simp; ring
      have hr0 : 0 ≤ r := by linarith
      have hnonneg : 0 ≤ r ^ K * (2 * r - 1) / (2 * (1 - r)) :=
        div_nonneg (mul_nonneg (pow_nonneg hr0 K) (by linarith)) (by linarith)
      linarith
    have heval : (((n ^ 2 : ℕ) : ℚ) / (2 * (2 ^ lam : ℚ))) * (1 / (2 * (1 - r))) =
        ((lam * n ^ 2 : ℕ) : ℚ) / (4 * ((2 ^ lam - n ^ 2 : ℕ) : ℚ)) := by
      have h1r_eq : 1 - r = ((2 ^ lam - n ^ 2 : ℕ) : ℚ) / ((lam * 2 ^ lam : ℕ) : ℚ) := by
        dsimp [r]; ring
      rw [h1r_eq]
      have hne1 : ((2 ^ lam - n ^ 2 : ℕ) : ℚ) ≠ 0 := by
        have : 0 < 2 ^ lam - n ^ 2 := by omega
        exact_mod_cast (ne_of_gt this)
      have hne2 : (2 : ℚ) ^ lam ≠ 0 := by positivity
      have hne3 : (lam : ℚ) ≠ 0 := by positivity
      push_cast
      field_simp
      norm_num
    calc
      ((2 ^ M - connectingCount G : ℕ) : ℚ) / (2 ^ M : ℚ)
          ≤ N K / (2 ^ (lam + K) : ℚ) + (1 / 2 : ℚ) * ∑ j ∈ range K, N j / (2 ^ (lam + j) : ℚ) := hdis
      _ ≤ (((n ^ 2 : ℕ) : ℚ) / (2 * (2 ^ lam : ℚ))) *
            (r ^ K + (1 / 2 : ℚ) * ∑ j ∈ range K, r ^ j) := hsum_r
      _ ≤ (((n ^ 2 : ℕ) : ℚ) / (2 * (2 ^ lam : ℚ))) * (1 / (2 * (1 - r))) :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = ((lam * n ^ 2 : ℕ) : ℚ) / (4 * ((2 ^ lam - n ^ 2 : ℕ) : ℚ)) := heval
  have hden_pos : (0 : ℚ) < 4 * ((2 ^ lam - n ^ 2 : ℕ) : ℚ) := by
    have : 0 < 2 ^ lam - n ^ 2 := by omega
    positivity
  have hcross : ((2 ^ M - connectingCount G : ℕ) : ℚ) * (4 * ((2 ^ lam - n ^ 2 : ℕ) : ℚ)) ≤
      ((lam * n ^ 2 : ℕ) : ℚ) * (2 ^ M : ℚ) :=
    (div_le_div_iff₀ (by positivity) hden_pos).mp hmain_q
  have hnat_q : ((4 * (2 ^ lam - n ^ 2) * (2 ^ M - connectingCount G) : ℕ) : ℚ) ≤
      ((lam * n ^ 2 * 2 ^ M : ℕ) : ℚ) := by
    push_cast at hcross ⊢; linarith
  exact_mod_cast hnat_q

/-- Every `lam`-edge-connected graph on `Fin n` (`2 ≤ n`) satisfying
`(lam + 2) * n ^ 2 < 2 ^ (lam + 1)` has all-terminal reliability strictly above `1/2`,
and is therefore never half-connected. -/
theorem edge_conn_gt_half {n lam : ℕ} (hn2 : 2 ≤ n)
    {G : SimpleGraph (Fin n)} (hec : IsEdgeConnected G lam)
    (hcond : (lam + 2) * n ^ 2 < 2 ^ (lam + 1)) :
    2 ^ G.edgeSet.ncard < 2 * connectingCount G ∧ ¬ IsHalfConnected G := by
  have hlam1 : 1 ≤ lam := by
    by_contra h0
    have hl : lam = 0 := by omega
    subst hl
    have : 2 * 4 ≤ 2 * n ^ 2 := Nat.mul_le_mul_left 2 (by nlinarith)
    norm_num at hcond
    omega
  have hpow : n ^ 2 < 2 ^ lam := by
    rw [pow_succ' 2 lam] at hcond
    have : 3 * n ^ 2 ≤ (lam + 2) * n ^ 2 := Nat.mul_le_mul_right _ (by omega)
    omega
  have hbd := edge_conn_disconn_bound hn2 hlam1 hec hpow
  have hcoeff_lt : lam * n ^ 2 < 2 * (2 ^ lam - n ^ 2) := by
    rw [pow_succ' 2 lam] at hcond
    zify [le_of_lt hpow] at hcond ⊢
    nlinarith
  have h2m_pos : 0 < 2 ^ G.edgeSet.ncard := Nat.two_pow_pos _
  have hstrict : 2 * (2 ^ G.edgeSet.ncard - connectingCount G) < 2 ^ G.edgeSet.ncard := by
    by_contra hge
    have hge' : 2 ^ G.edgeSet.ncard ≤ 2 * (2 ^ G.edgeSet.ncard - connectingCount G) := by omega
    have hpos_d : 0 < 2 ^ lam - n ^ 2 := by omega
    have h1 : 2 * (2 ^ lam - n ^ 2) * 2 ^ G.edgeSet.ncard ≤
        4 * (2 ^ lam - n ^ 2) * (2 ^ G.edgeSet.ncard - connectingCount G) := by nlinarith
    have h2 : lam * n ^ 2 * 2 ^ G.edgeSet.ncard <
        2 * (2 ^ lam - n ^ 2) * 2 ^ G.edgeSet.ncard :=
      Nat.mul_lt_mul_of_pos_right hcoeff_lt h2m_pos
    omega
  have hcc_le : connectingCount G ≤ 2 ^ G.edgeSet.ncard := by
    rw [← all_subgraphs_card G]
    exact Set.ncard_le_ncard (fun _ h => h.1) (Set.toFinite _)
  have hgt : 2 ^ G.edgeSet.ncard < 2 * connectingCount G := by omega
  exact ⟨hgt, fun h => by unfold IsHalfConnected at h; omega⟩

/-- Universal logarithmic edge-connectivity upper bound: every half-connected graph
`G : SimpleGraph (Fin n)` has a nontrivial cut `A` of size `k = (cutEdges G A).ncard`
satisfying `2 ^ (k + 1) ≤ (k + 2) * n ^ 2`. -/
theorem half_edge_conn_bound {n : ℕ} {G : SimpleGraph (Fin n)} (hhalf : IsHalfConnected G) :
    ∃ A : Finset (Fin n), A.Nonempty ∧ A ≠ univ ∧
      2 ^ ((cutEdges G A).ncard + 1) ≤ ((cutEdges G A).ncard + 2) * n ^ 2 := by
  have hn2 : 2 ≤ n := half_connected_two_le_order hhalf
  let S := univ.filter (fun A : Finset (Fin n) => A.Nonempty ∧ A ≠ univ)
  have hSne : S.Nonempty := by
    refine ⟨{⟨0, by omega⟩}, mem_filter.mpr ⟨mem_univ _, singleton_nonempty _, ?_⟩⟩
    intro hAu
    have hcard := congrArg Finset.card hAu
    rw [card_singleton, card_univ, Fintype.card_fin] at hcard
    omega
  obtain ⟨A, hAS, hAmin⟩ := Finset.exists_min_image S (fun A => (cutEdges G A).ncard) hSne
  have hAne := (mem_filter.mp hAS).2.1
  have hAnu := (mem_filter.mp hAS).2.2
  refine ⟨A, hAne, hAnu, ?_⟩
  by_contra hlt
  have hcond : ((cutEdges G A).ncard + 2) * n ^ 2 < 2 ^ ((cutEdges G A).ncard + 1) := by omega
  have hec : IsEdgeConnected G (cutEdges G A).ncard := fun B hBne hBnu =>
    hAmin B (mem_filter.mpr ⟨mem_univ B, hBne, hBnu⟩)
  exact (edge_conn_gt_half hn2 hec hcond).2 hhalf

/-! ### Part 4: Diameter-`≤ 2` minimum-degree bound & logarithmic vertex-cut bound -/

private lemma cutEdges_compl {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    cutEdges G Aᶜ = cutEdges G A := by
  ext e
  simp only [cutEdges, Set.mem_ofPred_eq, compl_compl]
  tauto

private lemma cutEdges_card_ge_deg {n d : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (hdeg : ∀ v : Fin n, d ≤ G.degree v) (hA1 : 1 ≤ A.card) (hAd : A.card ≤ d) :
    d ≤ (cutEdges G A).ncard := by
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
    have hfc : Fintype.card {y : Fin n // y ∈ Aᶜ ∧ G.Adj x.1 y} = (G.neighborFinset x.1 ∩ Aᶜ).card := by
      rw [Fintype.card_subtype]
      congr 1; ext y
      simp only [mem_filter, mem_univ, true_and, mem_inter, mem_neighborFinset]
      exact and_comm
    have hdx := hdeg x.1
    omega
  have hquad : d ≤ A.card * (d + 1 - A.card) := by
    have h1 : 0 ≤ (A.card - 1 : ℤ) * (d - A.card : ℤ) := by
      have : (0 : ℤ) ≤ (A.card : ℤ) - 1 := by omega
      have : (0 : ℤ) ≤ (d : ℤ) - (A.card : ℤ) := by omega
      nlinarith
    zify [hA1, show A.card ≤ d + 1 by omega] at h1 ⊢
    nlinarith
  have hcard_pairs : A.card * (d + 1 - A.card) ≤
      Fintype.card (Σ x : A, {y : Fin n // y ∈ Aᶜ ∧ G.Adj x.1 y}) := by
    rw [Fintype.card_sigma]
    calc
      A.card * (d + 1 - A.card) = ∑ _x : A, (d + 1 - A.card) := by
        rw [sum_const, card_univ, Fintype.card_coe, smul_eq_mul]
      _ ≤ ∑ x : A, Fintype.card {y : Fin n // y ∈ Aᶜ ∧ G.Adj x.1 y} :=
        sum_le_sum (fun x _ => hcard_each x)
  refine hquad.trans (hcard_pairs.trans ?_)
  rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
  refine Set.ncard_le_ncard_of_injOn (fun p => s(p.1.1, p.2.1)) ?_ ?_ (Set.toFinite _)
  · rintro ⟨⟨x, hx⟩, ⟨y, hyc, hxy⟩⟩ _
    exact ⟨(mem_edgeSet _).mpr hxy, ⟨x, hx, Sym2.mem_mk_left _ _⟩, ⟨y, hyc, Sym2.mem_mk_right _ _⟩⟩
  · rintro ⟨⟨x1, hx1⟩, ⟨y1, hyc1, _⟩⟩ _ ⟨⟨x2, hx2⟩, ⟨y2, hyc2, _⟩⟩ _ heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨_, hyx⟩
    · rfl
    · have hyx' : y1 = x2 := hyx
      exact ((mem_compl.mp hyc1) (hyx' ▸ hx2)).elim

/-- Plesník's theorem: every graph of diameter `≤ 2` is maximally edge-connected
(`IsEdgeConnected G d` whenever `∀ v, d ≤ G.degree v`). -/
theorem diam_two_edge_conn_eq_min_deg {n d : ℕ} {G : SimpleGraph (Fin n)}
    (hdiam : ∀ u v : Fin n, u ≠ v → G.Adj u v ∨ ∃ w : Fin n, G.Adj u w ∧ G.Adj w v)
    (hdeg : ∀ v : Fin n, d ≤ G.degree v) :
    IsEdgeConnected G d := by
  intro A hAne hAnu
  by_cases hAd : A.card ≤ d
  · exact cutEdges_card_ge_deg G A hdeg (card_pos.mpr hAne) hAd
  · have hAcne : Aᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h; apply hAnu; rw [← compl_compl A, h, compl_empty]
    by_cases hAcd : Aᶜ.card ≤ d
    · rw [← cutEdges_compl]
      exact cutEdges_card_ge_deg G Aᶜ hdeg (card_pos.mpr hAcne) hAcd
    · by_contra hlt
      -- Fewer than `d` cut edges leaves an interior vertex in `A` with no neighbor in `Aᶜ`
      -- and an interior vertex in `Aᶜ` with no neighbor in `A`.
      let bdA := A.filter (fun u => ∃ v ∈ Aᶜ, G.Adj u v)
      let bdB := Aᶜ.filter (fun v => ∃ u ∈ A, G.Adj u v)
      have hbdA_le : bdA.card ≤ (cutEdges G A).ncard := by
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_le_ncard_of_injOn
          (fun u => if h : ∃ v ∈ Aᶜ, G.Adj u v then s(u, Classical.choose h) else s(u, u))
          ?_ ?_ (Set.toFinite _)
        · intro u hu
          have hmem := (mem_filter.mp (Finset.mem_coe.mp hu))
          have hex : ∃ v ∈ Aᶜ, G.Adj u v := hmem.2
          rw [dif_pos hex]
          have hspec := Classical.choose_spec hex
          exact ⟨(mem_edgeSet _).mpr hspec.2, ⟨u, hmem.1, Sym2.mem_mk_left _ _⟩,
            ⟨Classical.choose hex, hspec.1, Sym2.mem_mk_right _ _⟩⟩
        · intro u₁ hu₁ u₂ hu₂ heq
          have h1 := (mem_filter.mp (Finset.mem_coe.mp hu₁))
          have h2 := (mem_filter.mp (Finset.mem_coe.mp hu₂))
          dsimp only at heq
          rw [dif_pos h1.2, dif_pos h2.2] at heq
          rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨hu1, _⟩
          · rfl
          · exfalso
            have hv2 := (Classical.choose_spec h2.2).1
            exact (mem_compl.mp hv2) (hu1 ▸ h1.1)
      have hbdB_le : bdB.card ≤ (cutEdges G A).ncard := by
        rw [← Set.ncard_coe_finset, ← cutEdges_compl]
        refine Set.ncard_le_ncard_of_injOn
          (fun v => if h : ∃ u ∈ A, G.Adj u v then s(v, Classical.choose h) else s(v, v))
          ?_ ?_ (Set.toFinite _)
        · intro v hv
          have hmem := (mem_filter.mp (Finset.mem_coe.mp hv))
          have hex : ∃ u ∈ A, G.Adj u v := hmem.2
          rw [dif_pos hex]
          have hspec := Classical.choose_spec hex
          exact ⟨(mem_edgeSet _).mpr hspec.2.symm, ⟨v, hmem.1, Sym2.mem_mk_left _ _⟩,
            ⟨Classical.choose hex, by simpa using hspec.1, Sym2.mem_mk_right _ _⟩⟩
        · intro v₁ hv₁ v₂ hv₂ heq
          have h1 := (mem_filter.mp (Finset.mem_coe.mp hv₁))
          have h2 := (mem_filter.mp (Finset.mem_coe.mp hv₂))
          dsimp only at heq
          rw [dif_pos h1.2, dif_pos h2.2] at heq
          rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨hv1, _⟩
          · rfl
          · exfalso
            have hu2 := (Classical.choose_spec h2.2).1
            exact (mem_compl.mp h1.1) (hv1 ▸ hu2)
      have hA_int : (A \ bdA).Nonempty := by
        rw [← card_pos, card_sdiff_of_subset (filter_subset _ _)]
        change 0 < A.card - bdA.card
        omega
      have hB_int : (Aᶜ \ bdB).Nonempty := by
        rw [← card_pos, card_sdiff_of_subset (filter_subset _ _)]
        change 0 < Aᶜ.card - bdB.card
        omega
      obtain ⟨u, hu⟩ := hA_int
      obtain ⟨v, hv⟩ := hB_int
      have huA : u ∈ A := (mem_sdiff.mp hu).1
      have hu_no : ∀ w ∈ Aᶜ, ¬ G.Adj u w := fun w hw hadj =>
        (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨huA, w, hw, hadj⟩)
      have hvB : v ∈ Aᶜ := (mem_sdiff.mp hv).1
      have hv_no : ∀ w ∈ A, ¬ G.Adj w v := fun w hw hadj =>
        (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨hvB, w, hw, hadj⟩)
      have huv_ne : u ≠ v := fun h => (mem_compl.mp hvB) (h ▸ huA)
      rcases hdiam u v huv_ne with hadj | ⟨w, huw, hwv⟩
      · exact hu_no v hvB hadj
      · by_cases hwA : w ∈ A
        · exact hv_no w hwA hwv
        · exact hu_no w (mem_compl.mpr hwA) huw

/-- Every half-connected graph of diameter `≤ 2` has a vertex of logarithmic degree:
`∃ v, 2 ^ (G.degree v + 1) ≤ (G.degree v + 2) * n ^ 2`. -/
theorem half_diam_two_min_deg_bound {n : ℕ} {G : SimpleGraph (Fin n)}
    (hdiam : ∀ u v : Fin n, u ≠ v → G.Adj u v ∨ ∃ w : Fin n, G.Adj u w ∧ G.Adj w v)
    (hhalf : IsHalfConnected G) :
    ∃ v : Fin n, 2 ^ (G.degree v + 1) ≤ (G.degree v + 2) * n ^ 2 := by
  have hn2 : 2 ≤ n := half_connected_two_le_order hhalf
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨v, _, hvmin⟩ := Finset.exists_min_image (univ : Finset (Fin n)) (fun x => G.degree x) hne
  refine ⟨v, ?_⟩
  by_contra hlt
  have hcond : (G.degree v + 2) * n ^ 2 < 2 ^ (G.degree v + 1) := by omega
  have hec : IsEdgeConnected G (G.degree v) :=
    diam_two_edge_conn_eq_min_deg hdiam (fun x => hvmin x (mem_univ x))
  exact (edge_conn_gt_half hn2 hec hcond).2 hhalf

private lemma eleven_mul_sq_lt_pow {n : ℕ} (hn : 11 ≤ n) :
    (n + 1) * n ^ 2 < 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h11 : n < 11
    · have : n = 10 := by omega
      subst this; decide
    · have ih' := ih (by omega)
      rw [pow_succ' 2 n]
      have hpoly : (n + 1 + 1) * (n + 1) ^ 2 ≤ 2 * ((n + 1) * n ^ 2) := by
        nlinarith
      omega

/-- Every half-connected graph of order `n ≥ 11` has a logarithmic vertex cut `S`:
`G - S` has at least `2` vertices, is disconnected, and `2 ^ (S.card + 1) ≤ (S.card + 2) * n ^ 2`. -/
theorem half_vertex_cut_bound {n : ℕ} {G : SimpleGraph (Fin n)} (hn : 11 ≤ n)
    (hhalf : IsHalfConnected G) :
    ∃ S : Finset (Fin n), 2 ≤ Sᶜ.card ∧
      ¬ (G.induce ((Sᶜ : Finset (Fin n)) : Set (Fin n))).Connected ∧
      2 ^ (S.card + 1) ≤ (S.card + 2) * n ^ 2 := by
  obtain ⟨A, hAne, hAnu, hcut_bd⟩ := half_edge_conn_bound hhalf
  have hAcne : Aᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h; apply hAnu; rw [← compl_compl A, h, compl_empty]
  -- Since `n ≥ 11` and `2^(k+1) ≤ (k+2) * n^2`, we have `k < n - 1`, so there is a non-edge across `(A, Aᶜ)`.
  have hk_lt : (cutEdges G A).ncard < n - 1 := by
    by_contra hge
    have hge' : n - 1 ≤ (cutEdges G A).ncard := by omega
    have hmono : ∀ t, n - 1 ≤ t → (t + 2) * n ^ 2 < 2 ^ (t + 1) := by
      intro t ht
      induction t with
      | zero => omega
      | succ t ih =>
        by_cases hbase : t < n - 1
        · have ht_eq : t + 1 = n - 1 := by omega
          rw [ht_eq, show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega]
          exact eleven_mul_sq_lt_pow hn
        · have ih' := ih (by omega)
          rw [pow_succ' 2 (t + 1)]
          have hlin : (t + 1 + 2) * n ^ 2 ≤ 2 * ((t + 2) * n ^ 2) := by nlinarith
          omega
    have := hmono (cutEdges G A).ncard hge'
    omega
  have hex_nonadj : ∃ u ∈ A, ∃ v ∈ Aᶜ, ¬ G.Adj u v := by
    by_contra hall
    push Not at hall
    have hprod_le : A.card * Aᶜ.card ≤ (cutEdges G A).ncard := by
      rw [← Finset.card_product, ← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard_of_injOn (fun p => s(p.1, p.2)) ?_ ?_ (Set.toFinite _)
      · intro p hp
        obtain ⟨hp1, hp2⟩ := mem_product.mp (Finset.mem_coe.mp hp)
        exact ⟨(mem_edgeSet _).mpr (hall p.1 hp1 p.2 hp2),
          ⟨p.1, hp1, Sym2.mem_mk_left _ _⟩, ⟨p.2, hp2, Sym2.mem_mk_right _ _⟩⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        obtain ⟨h11, h12⟩ := mem_product.mp (Finset.mem_coe.mp hp₁)
        obtain ⟨h21, h22⟩ := mem_product.mp (Finset.mem_coe.mp hp₂)
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨_, h2⟩
        · exact Prod.ext h1 h2
        · exact ((mem_compl.mp h12) (h2 ▸ h21)).elim
    have hsum : A.card + Aᶜ.card = n := by
      have := Finset.card_add_card_compl A
      rwa [Fintype.card_fin] at this
    have hA1 : 1 ≤ A.card := card_pos.mpr hAne
    have hAc1 : 1 ≤ Aᶜ.card := card_pos.mpr hAcne
    have hge_n : n - 1 ≤ A.card * Aᶜ.card := by
      have : 0 ≤ (A.card - 1 : ℤ) * (Aᶜ.card - 1 : ℤ) := by nlinarith
      zify [hA1, hAc1, show 1 ≤ n by omega] at this ⊢
      nlinarith
    omega
  obtain ⟨u, huA, v, hvAc, hnuv⟩ := hex_nonadj
  -- For every cut edge `e ∈ cutEdges G A`, pick one endpoint different from `u` and `v`.
  let pick (e : Sym2 (Fin n)) : Fin n :=
    if h : ∃ a ∈ A, a ∈ e ∧ a ≠ u then Classical.choose h
    else if h2 : ∃ b ∈ Aᶜ, b ∈ e ∧ b ≠ v then Classical.choose h2
    else u
  let cutF : Finset (Sym2 (Fin n)) := (cutEdges G A).toFinset
  let S : Finset (Fin n) := cutF.image pick
  have hS_card : S.card ≤ (cutEdges G A).ncard := by
    calc
      S.card ≤ cutF.card := card_image_le
      _ = (cutEdges G A).ncard := by rw [← Set.ncard_eq_toFinset_card']
  have hpick_spec : ∀ e ∈ cutEdges G A, pick e ∈ e ∧ pick e ≠ u ∧ pick e ≠ v := by
    intro e he
    obtain ⟨a, haA, hae⟩ := he.2.1
    obtain ⟨b, hbAc, hbe⟩ := he.2.2
    by_cases hau : a ≠ u
    · have hex : ∃ a' ∈ A, a' ∈ e ∧ a' ≠ u := ⟨a, haA, hae, hau⟩
      simp only [pick, dif_pos hex]
      have hs := Classical.choose_spec hex
      refine ⟨hs.2.1, hs.2.2, fun hveq => (mem_compl.mp hvAc) (hveq ▸ hs.1)⟩
    · have hau' : a = u := by push Not at hau; exact hau
      have hbv : b ≠ v := by
        intro hbv'
        subst hau'; subst hbv'
        have he_eq : e = s(a, b) := by
          induction e using Sym2.inductionOn with
          | _ x y =>
            rcases Sym2.mem_iff.mp hae with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hbe with rfl | rfl
            · exact ((mem_compl.mp hbAc) haA).elim
            · rfl
            · exact Sym2.eq_swap
            · exact ((mem_compl.mp hbAc) haA).elim
        exact hnuv ((mem_edgeSet _).mp (he_eq ▸ he.1))
      have hno1 : ¬ ∃ a' ∈ A, a' ∈ e ∧ a' ≠ u := by
        rintro ⟨a', ha'A, ha'e, ha'u⟩
        induction e using Sym2.inductionOn with
        | _ x y =>
          rcases Sym2.mem_iff.mp hae with rfl | rfl <;>
          rcases Sym2.mem_iff.mp hbe with rfl | rfl
          · exact ((mem_compl.mp hbAc) haA).elim
          · rcases Sym2.mem_iff.mp ha'e with rfl | rfl
            · exact ha'u hau'
            · exact (mem_compl.mp hbAc) ha'A
          · rcases Sym2.mem_iff.mp ha'e with rfl | rfl
            · exact (mem_compl.mp hbAc) ha'A
            · exact ha'u hau'
          · exact ((mem_compl.mp hbAc) haA).elim
      have hex2 : ∃ b' ∈ Aᶜ, b' ∈ e ∧ b' ≠ v := ⟨b, hbAc, hbe, hbv⟩
      simp only [pick, dif_neg hno1, dif_pos hex2]
      have hs := Classical.choose_spec hex2
      refine ⟨hs.2.1, fun hueq => (mem_compl.mp hs.1) (hueq ▸ huA), hs.2.2⟩
  have huSc : u ∈ Sᶜ := by
    rw [mem_compl]; intro huS
    obtain ⟨e, he, hpe⟩ := mem_image.mp huS
    exact (hpick_spec e (Set.mem_toFinset.mp he)).2.1 hpe
  have hvSc : v ∈ Sᶜ := by
    rw [mem_compl]; intro hvS
    obtain ⟨e, he, hpe⟩ := mem_image.mp hvS
    exact (hpick_spec e (Set.mem_toFinset.mp he)).2.2 hpe
  have huv_ne : u ≠ v := fun h => (mem_compl.mp hvAc) (h ▸ huA)
  have hSc2 : 2 ≤ Sᶜ.card := by
    have hsub : ({u, v} : Finset (Fin n)) ⊆ Sᶜ := by
      intro x hx; rcases mem_insert.mp hx with rfl | hx'
      · exact huSc
      · exact (mem_singleton.mp hx') ▸ hvSc
    have := card_le_card hsub
    rwa [card_pair huv_ne] at this
  have hdisc : ¬ (G.induce ((Sᶜ : Finset (Fin n)) : Set (Fin n))).Connected := by
    intro hconn
    obtain ⟨w⟩ := hconn ⟨u, huSc⟩ ⟨v, hvSc⟩
    have hstay : ∀ {x y : (Sᶜ : Finset (Fin n))},
        (G.induce ((Sᶜ : Finset (Fin n)) : Set (Fin n))).Walk x y → x.1 ∈ A → y.1 ∈ A := by
      intro x y p
      induction p with
      | nil => exact id
      | @cons x y z hxy _ ih =>
        intro hxA
        apply ih
        by_contra hyA
        have hcut : s(x.1, y.1) ∈ cutEdges G A :=
          ⟨(mem_edgeSet _).mpr hxy, ⟨x.1, hxA, Sym2.mem_mk_left _ _⟩,
            ⟨y.1, mem_compl.mpr hyA, Sym2.mem_mk_right _ _⟩⟩
        have hmemS : pick s(x.1, y.1) ∈ S := mem_image.mpr ⟨_, Set.mem_toFinset.mpr hcut, rfl⟩
        have hmem_e := (hpick_spec s(x.1, y.1) hcut).1
        rcases Sym2.mem_iff.mp hmem_e with heq | heq
        · exact (mem_compl.mp x.2) (heq ▸ hmemS)
        · exact (mem_compl.mp y.2) (heq ▸ hmemS)
    exact (mem_compl.mp hvAc) (hstay w huA)
  -- Monotonicity: `S.card ≤ k` and `2^(k+1) ≤ (k+2) * n^2` implies `2^(S.card+1) ≤ (S.card+2) * n^2`.
  have hS_bd : 2 ^ (S.card + 1) ≤ (S.card + 2) * n ^ 2 := by
    by_contra hgt
    have hlt' : (S.card + 2) * n ^ 2 < 2 ^ (S.card + 1) := by omega
    have hup : ∀ t, S.card ≤ t → (t + 2) * n ^ 2 < 2 ^ (t + 1) := by
      intro t ht
      induction t with
      | zero =>
        have h0 : S.card = 0 := by omega
        rwa [h0] at hlt'
      | succ t ih =>
        by_cases hbase : t < S.card
        · have : t + 1 = S.card := by omega
          rwa [this]
        · have ih' := ih (by omega)
          rw [pow_succ' 2 (t + 1)]
          have hlin : (t + 1 + 2) * n ^ 2 ≤ 2 * ((t + 2) * n ^ 2) := by nlinarith
          omega
    have := hup (cutEdges G A).ncard hS_card
    omega
  exact ⟨S, hSc2, hdisc, hS_bd⟩

#print axioms karger_cut_count_pow
#print axioms edge_conn_disconn_bound
#print axioms edge_conn_gt_half
#print axioms half_edge_conn_bound
#print axioms diam_two_edge_conn_eq_min_deg
#print axioms half_diam_two_min_deg_bound
#print axioms half_vertex_cut_bound
end OMA.S_half_connected_spanning_subgraphs.EdgeConnectivity
