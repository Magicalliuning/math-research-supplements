import VertexTransitiveDirac
import EdgeTransitiveAndSmallOrders
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Universal Moore-bound + Karger/Mader finiteness theorems for bounded-diameter
regular and vertex-transitive graphs, complete finite classification of all Johnson
graphs `J(n, k)` (`k ≥ 2`) and all Kneser graphs `KG(n, k)` (`k ≥ 2`), and the
exact order-7 half-connected graph witness (stellated triangular prism / complement
of `Θ(2, 3, 3)`).

Main results:
* `diam_two_order_le_one_add_mul` and `regular_diam_two_moore_bound`: every diameter-`≤ 2`
  graph with max degree `≤ Δ` satisfies `n ≤ 1 + deg(v₀) * Δ` (hence `n ≤ d ^ 2 + 1`
  when `d`-regular).
* `half_regular_diam_two_deg_le_21` and `half_srg_order_le_442`: every half-connected
  `d`-regular diameter-`≤ 2` graph (in particular every connected strongly regular graph
  `srg(n, d, λ, μ)` with `μ ≥ 1`) satisfies `d ≤ 21` and `n ≤ 442`.
* `half_diam_two_bounded_ratio_bound`: every diameter-`≤ 2` half-connected graph with
  `∀ u, G.degree u ≤ c * δ` satisfies `2 ^ (δ + 1) ≤ (δ + 2) * (1 + c * δ ^ 2) ^ 2`.
* `ball_card_le_pow`, `half_vertexTransitive_diam_moore_bound`, and
  `half_vertexTransitive_diam_three_bound`: every vertex-transitive half-connected graph
  of diameter `≤ D` satisfies `n ≤ (d + 1) ^ D` and `2 ^ (d + 1) ≤ (d + 2) * (d + 1) ^ (2 * D)`
  (forcing `d ≤ 35` and `n ≤ 36 ^ 3 = 46656` for diameter `≤ 3`, and unbounded diameter
  `D = Ω(log n / log log n)` along any infinite vertex-transitive family).
* `johnsonGraph_vertexTransitive`, `johnsonGraph_degree`, `half_triangularGraph_order_le_8`,
  and `half_johnsonGraph_order_le_8`: every half-connected Johnson graph `J(n, k)` with
  `2 ≤ k ≤ n - k` satisfies `k ≤ 3` and `n ≤ 8` (in particular every triangular line graph
  `T(n) = L(K_n) = J(n, 2)` satisfies `n ≤ 8`).
* `kneserGraph_vertexTransitive`, `kneserGraph_degree`, `half_kneserGraph_k2_le_7`,
  `half_oddGraph_le_4`, and `half_kneserGraph_finite`: pinching from BOTH sides of the
  vertex-transitive double-logarithmic sandwich forces every half-connected Kneser graph
  `KG(n, k)` (`k ≥ 2, n ≥ 2k + 1`) to satisfy `k ≤ 5` and `n ≤ 12` (and `k ≤ 4` for all
  odd graphs `O_{k+1} = KG(2k + 1, k)`).
* `half7Graph_isHalfConnected` and `exists_half_order_seven`: kernel-verified witness on
  `Fin 7` (`13` edges, `4096 = 2 ^ 12` connected spanning subgraphs), showing `7` is the
  exact smallest non-complete half-connected order. -/
namespace OMA.S_half_connected_spanning_subgraphs.DiameterMooreJohnsonKneser
open SimpleGraph Finset Degenerate Structure EdgeConnectivity VertexTransitiveDirac
  EdgeTransitiveSmall
open scoped Classical

/-! ### Part 1: Diameter-`≤ 2` Moore bound & finiteness of regular / SRG graphs -/

/-- Moore bound for diameter-`≤ 2` graphs: if every vertex has distance `≤ 2` from `v₀`
and maximum degree is at most `Δ`, then `n ≤ 1 + G.degree v₀ * Δ`. -/
theorem diam_two_order_le_one_add_mul {n Δ : ℕ} {G : SimpleGraph (Fin n)}
    (v₀ : Fin n)
    (hdiam : ∀ x : Fin n, x = v₀ ∨ G.Adj v₀ x ∨ ∃ u : Fin n, G.Adj v₀ u ∧ G.Adj u x)
    (hmax : ∀ u : Fin n, G.degree u ≤ Δ) :
    n ≤ 1 + G.degree v₀ * Δ := by
  let N := G.neighborFinset v₀
  let B2 := N.biUnion (fun u => (G.neighborFinset u).erase v₀)
  have hcov : (univ : Finset (Fin n)) ⊆ insert v₀ (N ∪ B2) := by
    intro x _
    simp only [mem_insert, mem_union, N, B2, mem_neighborFinset, mem_biUnion, mem_erase]
    rcases hdiam x with rfl | hadj | ⟨u, hv₀u, hux⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hadj)
    · by_cases hxv : x = v₀
      · exact Or.inl hxv
      · exact Or.inr (Or.inr ⟨u, hv₀u, hxv, hux⟩)
  by_cases hd0 : G.degree v₀ = 0
  · have hN0 : N = ∅ := Finset.card_eq_zero.mp (by rw [card_neighborFinset_eq_degree, hd0])
    have hB0 : B2 = ∅ := by simp [B2, hN0]
    have hle := Finset.card_le_card hcov
    rw [hN0, hB0, union_empty, Finset.card_insert_of_notMem (by simp), card_empty, card_univ,
      Fintype.card_fin] at hle
    omega
  · have hΔ1 : 1 ≤ Δ := by
      have := hmax v₀; omega
    have hB2_le : B2.card ≤ N.card * (Δ - 1) := by
      calc
        B2.card ≤ ∑ u ∈ N, ((G.neighborFinset u).erase v₀).card := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ N, (Δ - 1) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have huv : v₀ ∈ G.neighborFinset u :=
            (mem_neighborFinset G u v₀).mpr ((mem_neighborFinset G v₀ u).mp hu).symm
          rw [Finset.card_erase_of_mem huv, card_neighborFinset_eq_degree]
          have := hmax u; omega
        _ = N.card * (Δ - 1) := by rw [sum_const, smul_eq_mul]
    have hle := Finset.card_le_card hcov
    rw [card_univ, Fintype.card_fin] at hle
    have hcard_ins : (insert v₀ (N ∪ B2)).card ≤ 1 + (N.card + B2.card) := by
      calc
        (insert v₀ (N ∪ B2)).card ≤ (N ∪ B2).card + 1 := card_insert_le _ _
        _ ≤ N.card + B2.card + 1 := by linarith [card_union_le N B2]
        _ = 1 + (N.card + B2.card) := by omega
    have hNcard : N.card = G.degree v₀ := card_neighborFinset_eq_degree G v₀
    have hmul : N.card + N.card * (Δ - 1) = N.card * Δ := by
      calc
        N.card + N.card * (Δ - 1) = N.card * (1 + (Δ - 1)) := by ring
        _ = N.card * Δ := by rw [show 1 + (Δ - 1) = Δ by omega]
    rw [hNcard] at hB2_le hcard_ins hmul
    omega

/-- Classic Moore bound for `d`-regular diameter-`≤ 2` graphs: `n ≤ d ^ 2 + 1`. -/
theorem regular_diam_two_moore_bound {n d : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 1 ≤ n)
    (hdiam : ∀ u v : Fin n, u ≠ v → G.Adj u v ∨ ∃ w : Fin n, G.Adj u w ∧ G.Adj w v)
    (hreg : ∀ v : Fin n, G.degree v = d) :
    n ≤ d ^ 2 + 1 := by
  let v₀ : Fin n := ⟨0, hn⟩
  have h := diam_two_order_le_one_add_mul v₀ (fun x => by
    by_cases hx : x = v₀
    · exact Or.inl hx
    · exact Or.inr (hdiam v₀ x (Ne.symm hx))) (fun u => (hreg u).le)
  rw [hreg v₀] at h
  have : d * d = d ^ 2 := by ring
  omega

private lemma two_pow_gt_moore_diam_two :
    ∀ d : ℕ, 22 ≤ d → (d + 2) * (d ^ 2 + 1) ^ 2 < 2 ^ (d + 1) := by
  intro d
  induction d with
  | zero => intro h; omega
  | succ d ih =>
    intro h22
    by_cases hbase : d < 22
    · have : d = 21 := by omega
      subst this; decide
    · have hih := ih (by omega)
      have hstep : (d + 3) * ((d + 1) ^ 2 + 1) ^ 2 ≤ 2 * ((d + 2) * (d ^ 2 + 1) ^ 2) := by
        have hd22 : (22 : ℕ) ≤ d := by omega
        -- Expand difference in ℤ where nlinarith closes cleanly
        zify at hd22 ⊢
        have h1 : 0 ≤ (d : ℤ) - 22 := by linarith
        nlinarith [sq_nonneg ((d : ℤ) - 22), sq_nonneg ((d : ℤ) ^ 2 - 484)]
      calc
        (d + 1 + 2) * ((d + 1) ^ 2 + 1) ^ 2 = (d + 3) * ((d + 1) ^ 2 + 1) ^ 2 := by ring
        _ ≤ 2 * ((d + 2) * (d ^ 2 + 1) ^ 2) := hstep
        _ < 2 * 2 ^ (d + 1) := Nat.mul_lt_mul_of_pos_left hih (by decide)
        _ = 2 ^ (d + 1 + 1) := (pow_succ' 2 (d + 1)).symm

/-- Every half-connected `d`-regular graph of diameter `≤ 2` satisfies `d ≤ 21` and `n ≤ 442`. -/
theorem half_regular_diam_two_deg_le_21 {n d : ℕ} {G : SimpleGraph (Fin n)}
    (hdiam : ∀ u v : Fin n, u ≠ v → G.Adj u v ∨ ∃ w : Fin n, G.Adj u w ∧ G.Adj w v)
    (hreg : ∀ v : Fin n, G.degree v = d) (hhalf : IsHalfConnected G) :
    d ≤ 21 ∧ n ≤ 442 := by
  have hn2 := half_connected_two_le_order hhalf
  have hsand := (regular_diam_two_sandwich hdiam hreg hhalf).2
  have hmoore := regular_diam_two_moore_bound (by omega) hdiam hreg
  have hcomb : 2 ^ (d + 1) ≤ (d + 2) * (d ^ 2 + 1) ^ 2 :=
    hsand.trans (Nat.mul_le_mul_left (d + 2) (Nat.pow_le_pow_left hmoore 2))
  have hd21 : d ≤ 21 := by
    by_contra hgt
    have := two_pow_gt_moore_diam_two d (by omega)
    omega
  refine ⟨hd21, ?_⟩
  have hsq : d ^ 2 ≤ 21 ^ 2 := Nat.pow_le_pow_left hd21 2
  omega

/-- A strongly regular graph `srg(n, d, lam, mu)`: `d`-regular, every adjacent pair has
`lam` common neighbors, and every non-adjacent distinct pair has `mu` common neighbors. -/
def IsStronglyRegular {n : ℕ} (G : SimpleGraph (Fin n)) (d lam mu : ℕ) : Prop :=
  (∀ v : Fin n, G.degree v = d) ∧
  (∀ u v : Fin n, G.Adj u v → (G.neighborFinset u ∩ G.neighborFinset v).card = lam) ∧
  (∀ u v : Fin n, u ≠ v → ¬ G.Adj u v → (G.neighborFinset u ∩ G.neighborFinset v).card = mu)

/-- Every half-connected strongly regular graph `srg(n, d, λ, μ)` with `μ ≥ 1`
(i.e. connected) satisfies `d ≤ 21` and `n ≤ 442`. -/
theorem half_srg_order_le_442 {n d lam mu : ℕ} {G : SimpleGraph (Fin n)}
    (hsrg : IsStronglyRegular G d lam mu) (hmu : 1 ≤ mu) (hhalf : IsHalfConnected G) :
    d ≤ 21 ∧ n ≤ 442 := by
  have hdiam : ∀ u v : Fin n, u ≠ v → G.Adj u v ∨ ∃ w : Fin n, G.Adj u w ∧ G.Adj w v := by
    intro u v huv
    by_cases hadj : G.Adj u v
    · exact Or.inl hadj
    · right
      have hcard := hsrg.2.2 u v huv hadj
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u ∩ G.neighborFinset v).card)
      have ⟨hw1, hw2⟩ := mem_inter.mp hw
      exact ⟨w, (mem_neighborFinset G u w).mp hw1, ((mem_neighborFinset G v w).mp hw2).symm⟩
  exact half_regular_diam_two_deg_le_21 hdiam hsrg.1 hhalf

/-- Every diameter-`≤ 2` half-connected graph whose maximum degree is at most `c` times
its minimum degree obeys an explicit exponential-vs-polynomial degree pinch. -/
theorem half_diam_two_bounded_ratio_bound {n c : ℕ} {G : SimpleGraph (Fin n)}
    (hdiam : ∀ u v : Fin n, u ≠ v → G.Adj u v ∨ ∃ w : Fin n, G.Adj u w ∧ G.Adj w v)
    (hratio : ∀ v u : Fin n, G.degree u ≤ c * G.degree v)
    (hhalf : IsHalfConnected G) :
    ∃ δ : ℕ, (∃ v : Fin n, G.degree v = δ) ∧
      n ≤ 1 + c * δ ^ 2 ∧ 2 ^ (δ + 1) ≤ (δ + 2) * (1 + c * δ ^ 2) ^ 2 := by
  obtain ⟨v₀, hv₀⟩ := half_diam_two_min_deg_bound hdiam hhalf
  have hmoore := diam_two_order_le_one_add_mul v₀ (fun x => by
    by_cases hx : x = v₀
    · exact Or.inl hx
    · exact Or.inr (hdiam v₀ x (Ne.symm hx))) (hratio v₀)
  have hmul : G.degree v₀ * (c * G.degree v₀) = c * G.degree v₀ ^ 2 := by ring
  rw [hmul] at hmoore
  exact ⟨G.degree v₀, ⟨v₀, rfl⟩, hmoore,
    hv₀.trans (Nat.mul_le_mul_left (G.degree v₀ + 2) (Nat.pow_le_pow_left hmoore 2))⟩

/-! ### Part 2: General-diameter Moore bound for vertex-transitive graphs -/

/-- A graph has diameter at most `D` if every pair of vertices is joined by a walk of
length at most `D`. -/
def HasDiamLe {n : ℕ} (G : SimpleGraph (Fin n)) (D : ℕ) : Prop :=
  ∀ u v : Fin n, ∃ w : G.Walk u v, w.length ≤ D

/-- Ball-growth Moore bound: in any graph on `n ≥ 1` vertices with maximum degree `≤ d`
and diameter `≤ D`, `n ≤ (d + 1) ^ D`. -/
theorem ball_card_le_pow {n d D : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 1 ≤ n) (hmax : ∀ v : Fin n, G.degree v ≤ d) (hdiam : HasDiamLe G D) :
    n ≤ (d + 1) ^ D := by
  let v₀ : Fin n := ⟨0, hn⟩
  let Ball (k : ℕ) : Finset (Fin n) := univ.filter (fun x => ∃ w : G.Walk v₀ x, w.length ≤ k)
  have hball_le : ∀ k : ℕ, (Ball k).card ≤ (d + 1) ^ k := by
    intro k
    induction k with
    | zero =>
      have hsub : Ball 0 ⊆ {v₀} := by
        intro x hx
        obtain ⟨w, hw⟩ := (mem_filter.mp hx).2
        cases w with
        | nil => exact mem_singleton_self v₀
        | cons _ _ => simp at hw
      calc
        (Ball 0).card ≤ ({v₀} : Finset (Fin n)).card := Finset.card_le_card hsub
        _ = (d + 1) ^ 0 := by simp
    | succ k ih =>
      have hsub : Ball (k + 1) ⊆ Ball k ∪ (Ball k).biUnion (fun u => G.neighborFinset u) := by
        intro x hx
        obtain ⟨w, hw⟩ := (mem_filter.mp hx).2
        by_cases hle : w.length ≤ k
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ x, w, hle⟩)
        · cases hrev : w.reverse with
          | nil =>
            have h0 := congrArg SimpleGraph.Walk.length hrev
            simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_nil] at h0
            omega
          | @cons _ u _ hxu w' =>
            refine mem_union_right _ (mem_biUnion.mpr ⟨u, ?_, (mem_neighborFinset G u x).mpr hxu.symm⟩)
            refine mem_filter.mpr ⟨mem_univ u, w'.reverse, ?_⟩
            have hlen : w'.reverse.length + 1 = w.length := by
              have h1 := SimpleGraph.Walk.length_reverse w
              have h2 := SimpleGraph.Walk.length_reverse w'
              have h3 : w.reverse.length = w'.length + 1 := by rw [hrev]; rfl
              omega
            omega
      have hbi : ((Ball k).biUnion (fun u => G.neighborFinset u)).card ≤ (Ball k).card * d := by
        calc
          ((Ball k).biUnion (fun u => G.neighborFinset u)).card
              ≤ ∑ u ∈ Ball k, (G.neighborFinset u).card := Finset.card_biUnion_le
          _ ≤ ∑ _u ∈ Ball k, d := Finset.sum_le_sum fun u _ => by
              rw [card_neighborFinset_eq_degree]; exact hmax u
          _ = (Ball k).card * d := by rw [sum_const, smul_eq_mul]
      calc
        (Ball (k + 1)).card ≤ (Ball k ∪ (Ball k).biUnion (fun u => G.neighborFinset u)).card :=
          Finset.card_le_card hsub
        _ ≤ (Ball k).card + ((Ball k).biUnion (fun u => G.neighborFinset u)).card := card_union_le _ _
        _ ≤ (Ball k).card + (Ball k).card * d := Nat.add_le_add_left hbi _
        _ = (Ball k).card * (d + 1) := by ring
        _ ≤ (d + 1) ^ k * (d + 1) := Nat.mul_le_mul_right (d + 1) ih
        _ = (d + 1) ^ (k + 1) := (pow_succ (d + 1) k).symm
  have huniv : Ball D = univ := by
    ext x
    simp only [Ball, mem_filter, mem_univ, true_and, iff_true]
    exact hdiam v₀ x
  have hD := hball_le D
  rw [huniv, card_univ, Fintype.card_fin] at hD
  exact hD

/-- Universal bounded-diameter obstruction for vertex-transitive half-connected graphs:
combining Mader + Karger with the ball-growth Moore bound forces
`2 ^ (d + 1) ≤ (d + 2) * (d + 1) ^ (2 * D)` (which has only finitely many solutions `d`
for every fixed diameter `D`, forcing `D = Ω(log n / log log n)` along any infinite
vertex-transitive family). -/
theorem half_vertexTransitive_diam_moore_bound {n D : ℕ} {G : SimpleGraph (Fin n)}
    (hvt : IsVertexTransitive G) (hdiam : HasDiamLe G D) (hhalf : IsHalfConnected G) :
    ∃ d : ℕ, (∀ v : Fin n, G.degree v = d) ∧
      n ≤ (d + 1) ^ D ∧ 2 ^ (d + 1) ≤ (d + 2) * (d + 1) ^ (2 * D) := by
  have hn2 := half_connected_two_le_order hhalf
  let v₀ : Fin n := ⟨0, by omega⟩
  let d := G.degree v₀
  have hreg : ∀ v : Fin n, G.degree v = d := fun v => vertexTransitive_regular hvt v v₀
  have hsand := (half_vertexTransitive_deg_sandwich hvt hhalf v₀).2
  have hmoore := ball_card_le_pow (by omega) (fun v => (hreg v).le) hdiam
  have hsq : n ^ 2 ≤ (d + 1) ^ (2 * D) := by
    calc
      n ^ 2 ≤ ((d + 1) ^ D) ^ 2 := Nat.pow_le_pow_left hmoore 2
      _ = (d + 1) ^ (2 * D) := by rw [← pow_mul, mul_comm]
  exact ⟨d, hreg, hmoore, hsand.trans (Nat.mul_le_mul_left (d + 2) hsq)⟩

private lemma two_pow_gt_moore_diam_three :
    ∀ d : ℕ, 36 ≤ d → (d + 2) * (d + 1) ^ 6 < 2 ^ (d + 1) := by
  intro d
  induction d with
  | zero => intro h; omega
  | succ d ih =>
    intro h36
    by_cases hbase : d < 36
    · have : d = 35 := by omega
      subst this; decide
    · have hih := ih (by omega)
      have hstep : (d + 3) * (d + 2) ^ 6 ≤ 2 * ((d + 2) * (d + 1) ^ 6) := by
        -- For d ≥ 36, (d + 3) * (d + 2)^6 ≤ 2 * (d + 2) * (d + 1)^6 <=> (d+3)*(d+2)^5 ≤ 2*(d+1)^6
        suffices h5 : (d + 3) * (d + 2) ^ 5 ≤ 2 * (d + 1) ^ 6 by
          calc
            (d + 3) * (d + 2) ^ 6 = (d + 2) * ((d + 3) * (d + 2) ^ 5) := by ring
            _ ≤ (d + 2) * (2 * (d + 1) ^ 6) := Nat.mul_le_mul_left (d + 2) h5
            _ = 2 * ((d + 2) * (d + 1) ^ 6) := by ring
        have hratio : (d + 2) ^ 5 * 36 ^ 5 ≤ (37 * (d + 1)) ^ 5 := by
          rw [← mul_pow]
          refine Nat.pow_le_pow_left ?_ 5
          omega
        have hd36 : 36 ≤ d := by omega
        -- Check (d + 3) * 37^5 ≤ 2 * 36^5 * (d + 1) for d ≥ 36 (37^5 = 69343957, 2*36^5 = 120932352)
        have hmul1 : (d + 3) * 37 ^ 5 ≤ 2 * (d + 1) * 36 ^ 5 := by
          have : 37 ^ 5 = 69343957 := by decide
          have : 2 * 36 ^ 5 = 120932352 := by decide
          nlinarith
        have hcomb : (d + 3) * (d + 2) ^ 5 * 36 ^ 5 ≤ 2 * (d + 1) ^ 6 * 36 ^ 5 := by
          calc
            (d + 3) * (d + 2) ^ 5 * 36 ^ 5 = (d + 3) * ((d + 2) ^ 5 * 36 ^ 5) := by ring
            _ ≤ (d + 3) * (37 * (d + 1)) ^ 5 := Nat.mul_le_mul_left (d + 3) hratio
            _ = ((d + 3) * 37 ^ 5) * (d + 1) ^ 5 := by rw [mul_pow]; ring
            _ ≤ (2 * (d + 1) * 36 ^ 5) * (d + 1) ^ 5 := Nat.mul_le_mul_right _ hmul1
            _ = 2 * (d + 1) ^ 6 * 36 ^ 5 := by ring
        exact Nat.le_of_mul_le_mul_right hcomb (by decide : 0 < 36 ^ 5)
      calc
        (d + 1 + 2) * (d + 1 + 1) ^ 6 = (d + 3) * (d + 2) ^ 6 := by ring
        _ ≤ 2 * ((d + 2) * (d + 1) ^ 6) := hstep
        _ < 2 * 2 ^ (d + 1) := Nat.mul_lt_mul_of_pos_left hih (by decide)
        _ = 2 ^ (d + 1 + 1) := (pow_succ' 2 (d + 1)).symm

/-- Every vertex-transitive half-connected graph of diameter `≤ 3` satisfies
`d ≤ 35` and `n ≤ 36 ^ 3 = 46656`. -/
theorem half_vertexTransitive_diam_three_bound {n : ℕ} {G : SimpleGraph (Fin n)}
    (hvt : IsVertexTransitive G) (hdiam : HasDiamLe G 3) (hhalf : IsHalfConnected G) :
    ∃ d : ℕ, (∀ v : Fin n, G.degree v = d) ∧ d ≤ 35 ∧ n ≤ 46656 := by
  obtain ⟨d, hreg, hmoore, hcomb⟩ := half_vertexTransitive_diam_moore_bound hvt hdiam hhalf
  have hd35 : d ≤ 35 := by
    by_contra hgt
    have := two_pow_gt_moore_diam_three d (by omega)
    rw [show 2 * 3 = 6 by decide] at hcomb
    omega
  refine ⟨d, hreg, hd35, ?_⟩
  have hpow : (d + 1) ^ 3 ≤ 36 ^ 3 := Nat.pow_le_pow_left (by omega) 3
  omega

/-! ### Part 3: Complete finite classification of all Johnson graphs `J(n, k)` -/

/-- The `k`-subsets of `Fin n`. -/
abbrev KSub (n k : ℕ) := {S : Finset (Fin n) // S.card = k}

private lemma card_KSub (n k : ℕ) : Fintype.card (KSub n k) = n.choose k := by
  rw [Fintype.card_subtype]
  have heq : (univ.filter (fun S : Finset (Fin n) => S.card = k)) =
      Finset.powersetCard k (univ : Finset (Fin n)) := by
    ext S; simp [Finset.mem_powersetCard]
  rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private noncomputable def ksubEquiv (n k : ℕ) : KSub n k ≃ Fin (n.choose k) :=
  Fintype.equivFinOfCardEq (card_KSub n k)

/-- The Johnson graph `J(n, k)` on `Fin (n.choose k)`: two `k`-subsets of `Fin n`
are adjacent iff they differ by exchanging one element (`(S \ T).card = 1`). -/
noncomputable def johnsonGraph (n k : ℕ) : SimpleGraph (Fin (n.choose k)) where
  Adj u v := ((ksubEquiv n k).symm u).1 ≠ ((ksubEquiv n k).symm v).1 ∧
    (((ksubEquiv n k).symm u).1 \ ((ksubEquiv n k).symm v).1).card = 1
  symm := ⟨by
    intro u v ⟨hne, h1⟩
    refine ⟨hne.symm, ?_⟩
    set S := ((ksubEquiv n k).symm u).1
    set T := ((ksubEquiv n k).symm v).1
    have hS : S.card = k := ((ksubEquiv n k).symm u).2
    have hT : T.card = k := ((ksubEquiv n k).symm v).2
    have h1' := Finset.card_sdiff_add_card_inter S T
    have h2' := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm] at h2'
    omega⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma exists_perm_map_finset {n k : ℕ} (S T : Finset (Fin n))
    (hS : S.card = k) (hT : T.card = k) :
    ∃ σ : Equiv.Perm (Fin n), S.map σ.toEmbedding = T := by
  have hSc : Sᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hS]
  have hTc : Tᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hT]
  let e1 : (S : Set (Fin n)) ≃ (T : Set (Fin n)) :=
    Fintype.equivOfCardEq (by simp [hS, hT])
  let e2 : ((Sᶜ : Finset (Fin n)) : Set (Fin n)) ≃ ((Tᶜ : Finset (Fin n)) : Set (Fin n)) :=
    Fintype.equivOfCardEq (by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset, Set.ncard_coe_finset,
        hSc, hTc])
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun x => if hx : x ∈ S then (e1 ⟨x, hx⟩).1 else (e2 ⟨x, mem_compl.mpr hx⟩).1
      invFun := fun y => if hy : y ∈ T then (e1.symm ⟨y, hy⟩).1 else (e2.symm ⟨y, mem_compl.mpr hy⟩).1
      left_inv := fun x => by
        by_cases hx : x ∈ S
        · have h1 : (e1 ⟨x, hx⟩).1 ∈ T := (e1 ⟨x, hx⟩).2
          simp only [dif_pos hx, dif_pos h1, Subtype.coe_eta, Equiv.symm_apply_apply]
        · have hnot : (e2 ⟨x, mem_compl.mpr hx⟩).1 ∉ T := mem_compl.mp (e2 ⟨x, mem_compl.mpr hx⟩).2
          simp only [dif_neg hx, dif_neg hnot, Subtype.coe_eta, Equiv.symm_apply_apply]
      right_inv := fun y => by
        by_cases hy : y ∈ T
        · have h1 : (e1.symm ⟨y, hy⟩).1 ∈ S := (e1.symm ⟨y, hy⟩).2
          simp only [dif_pos hy, dif_pos h1, Subtype.coe_eta, Equiv.apply_symm_apply]
        · have hnot : (e2.symm ⟨y, mem_compl.mpr hy⟩).1 ∉ S := mem_compl.mp (e2.symm ⟨y, mem_compl.mpr hy⟩).2
          simp only [dif_neg hy, dif_neg hnot, Subtype.coe_eta, Equiv.apply_symm_apply] }
  refine ⟨σ, ?_⟩
  ext y
  simp only [mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [σ, Equiv.coe_fn_mk, dif_pos hx]
    exact (e1 ⟨x, hx⟩).2
  · intro hy
    refine ⟨(e1.symm ⟨y, hy⟩).1, (e1.symm ⟨y, hy⟩).2, ?_⟩
    have h1 : (e1.symm ⟨y, hy⟩).1 ∈ S := (e1.symm ⟨y, hy⟩).2
    simp only [σ, Equiv.coe_fn_mk, dif_pos h1, Subtype.coe_eta, Equiv.apply_symm_apply]

/-- Every Johnson graph `J(n, k)` is vertex-transitive. -/
theorem johnsonGraph_vertexTransitive (n k : ℕ) :
    IsVertexTransitive (johnsonGraph n k) := by
  intro u v
  obtain ⟨σ, hσ⟩ := exists_perm_map_finset
    ((ksubEquiv n k).symm u).1 ((ksubEquiv n k).symm v).1
    ((ksubEquiv n k).symm u).2 ((ksubEquiv n k).symm v).2
  let mapK : KSub n k ≃ KSub n k :=
    { toFun := fun S => ⟨S.1.map σ.toEmbedding, by rw [Finset.card_map, S.2]⟩
      invFun := fun S => ⟨S.1.map σ.symm.toEmbedding, by rw [Finset.card_map, S.2]⟩
      left_inv := fun S => Subtype.ext (by ext x; simp)
      right_inv := fun S => Subtype.ext (by ext x; simp) }
  let φ : Equiv.Perm (Fin (n.choose k)) :=
    ((ksubEquiv n k).symm.trans mapK).trans (ksubEquiv n k)
  refine ⟨{ toEquiv := φ, map_rel_iff' := ?_ }, ?_⟩
  · intro a b
    simp only [johnsonGraph, φ, Equiv.trans_apply, Equiv.symm_apply_apply, mapK, Equiv.coe_fn_mk]
    have hmap_ne : ((ksubEquiv n k).symm a).1.map σ.toEmbedding ≠
        ((ksubEquiv n k).symm b).1.map σ.toEmbedding ↔
        ((ksubEquiv n k).symm a).1 ≠ ((ksubEquiv n k).symm b).1 := by
      constructor
      · intro h he; exact h (by rw [he])
      · intro h he; exact h (Finset.map_injective σ.toEmbedding he)
    have hmap_sdiff : (((ksubEquiv n k).symm a).1.map σ.toEmbedding \
        ((ksubEquiv n k).symm b).1.map σ.toEmbedding).card =
        (((ksubEquiv n k).symm a).1 \ ((ksubEquiv n k).symm b).1).card := by
      have heq : ((ksubEquiv n k).symm a).1.map σ.toEmbedding \
          ((ksubEquiv n k).symm b).1.map σ.toEmbedding =
          (((ksubEquiv n k).symm a).1 \ ((ksubEquiv n k).symm b).1).map σ.toEmbedding := by
        ext z; simp only [mem_sdiff, mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, hnot⟩
          exact ⟨x, ⟨hx, fun hxb => hnot ⟨x, hxb, rfl⟩⟩, rfl⟩
        · rintro ⟨x, ⟨hxa, hxb⟩, rfl⟩
          exact ⟨⟨x, hxa, rfl⟩, fun ⟨x', hx', heq⟩ => hxb ((σ.injective heq) ▸ hx')⟩
      rw [heq, Finset.card_map]
    rw [hmap_ne, hmap_sdiff]
  · change φ u = v
    simp only [φ, Equiv.trans_apply, mapK, Equiv.coe_fn_mk]
    have hsub : (⟨((ksubEquiv n k).symm u).1.map σ.toEmbedding, by rw [Finset.card_map]; exact ((ksubEquiv n k).symm u).2⟩ : KSub n k) =
        (ksubEquiv n k).symm v := Subtype.ext hσ
    rw [hsub, Equiv.apply_symm_apply]

/-- Every vertex of the Johnson graph `J(n, k)` has degree `k * (n - k)`. -/
theorem johnsonGraph_degree {n k : ℕ} (_hk : k ≤ n) (u : Fin (n.choose k)) :
    (johnsonGraph n k).degree u = k * (n - k) := by
  let S := ((ksubEquiv n k).symm u).1
  have hS : S.card = k := ((ksubEquiv n k).symm u).2
  have hSc : Sᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hS]
  rw [← card_neighborFinset_eq_degree]
  have hprod : (S ×ˢ Sᶜ).card = k * (n - k) := by rw [Finset.card_product, hS, hSc]
  rw [← hprod]
  symm
  refine Finset.card_bij
    (fun p hp => ksubEquiv n k ⟨insert p.2 (S.erase p.1), by
      have hp1 : p.1 ∈ S := (mem_product.mp hp).1
      have hp2 : p.2 ∉ S := mem_compl.mp (mem_product.mp hp).2
      have hnot : p.2 ∉ S.erase p.1 := fun h => hp2 (mem_erase.mp h).2
      rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hp1, hS]
      have hk1 : 1 ≤ k := by rw [← hS]; exact Finset.card_pos.mpr ⟨p.1, hp1⟩
      omega⟩) ?_ ?_ ?_
  · rintro ⟨x, y⟩ hp
    have hx : x ∈ S := (mem_product.mp hp).1
    have hy : y ∉ S := mem_compl.mp (mem_product.mp hp).2
    have hxy : x ≠ y := fun h => hy (h ▸ hx)
    rw [mem_neighborFinset]
    simp only [johnsonGraph, Equiv.symm_apply_apply]
    have hsdiff : S \ insert y (S.erase x) = {x} := by
      ext z; simp only [mem_sdiff, mem_insert, mem_erase, mem_singleton]
      constructor
      · rintro ⟨hzS, hnot⟩
        by_contra hzx; exact hnot (Or.inr ⟨hzx, hzS⟩)
      · rintro rfl; exact ⟨hx, fun h => h.elim hxy (fun h' => h'.1 rfl)⟩
    refine ⟨?_, by rw [hsdiff, Finset.card_singleton]⟩
    intro heq
    have : x ∈ insert y (S.erase x) := heq ▸ hx
    simp [hxy] at this
  · rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hEq
    have hx₁ : x₁ ∈ S := (mem_product.mp hp₁).1
    have hy₁ : y₁ ∉ S := mem_compl.mp (mem_product.mp hp₁).2
    have hx₂ : x₂ ∈ S := (mem_product.mp hp₂).1
    have hy₂ : y₂ ∉ S := mem_compl.mp (mem_product.mp hp₂).2
    have hset : insert y₁ (S.erase x₁) = insert y₂ (S.erase x₂) :=
      congrArg Subtype.val ((ksubEquiv n k).injective hEq)
    have hx_eq : x₁ = x₂ := by
      by_contra hne
      have : x₁ ∈ insert y₂ (S.erase x₂) := mem_insert_of_mem (mem_erase.mpr ⟨hne, hx₁⟩)
      rw [← hset, mem_insert, mem_erase] at this
      rcases this with rfl | ⟨h, _⟩
      · exact hy₁ hx₁
      · exact h rfl
    have hy_eq : y₁ = y₂ := by
      have : y₁ ∈ insert y₂ (S.erase x₂) := hset ▸ mem_insert_self y₁ _
      rw [mem_insert, mem_erase] at this
      rcases this with rfl | ⟨_, hyS⟩
      · rfl
      · exact (hy₁ hyS).elim
    exact Prod.ext hx_eq hy_eq
  · intro v hv
    have hadj : (johnsonGraph n k).Adj u v := (mem_neighborFinset _ _ _).mp hv
    set T := ((ksubEquiv n k).symm v).1
    have hT : T.card = k := ((ksubEquiv n k).symm v).2
    have h1 : (S \ T).card = 1 := hadj.2
    have h2 : (T \ S).card = 1 := by
      have ha := Finset.card_sdiff_add_card_inter S T
      have hb := Finset.card_sdiff_add_card_inter T S
      rw [Finset.inter_comm] at hb; omega
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp h1
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp h2
    have hxST : x ∈ S \ T := hx_eq ▸ mem_singleton_self x
    have hyTS : y ∈ T \ S := hy_eq ▸ mem_singleton_self y
    have hxS : x ∈ S := (mem_sdiff.mp hxST).1
    have hxT : x ∉ T := (mem_sdiff.mp hxST).2
    have hyT : y ∈ T := (mem_sdiff.mp hyTS).1
    have hyS : y ∉ S := (mem_sdiff.mp hyTS).2
    refine ⟨(x, y), mem_product.mpr ⟨hxS, mem_compl.mpr hyS⟩, ?_⟩
    have hTeq : insert y (S.erase x) = T := by
      ext z; simp only [mem_insert, mem_erase]
      constructor
      · rintro (rfl | ⟨hzx, hzS⟩)
        · exact hyT
        · by_contra hzT
          have : z ∈ S \ T := mem_sdiff.mpr ⟨hzS, hzT⟩
          rw [hx_eq, mem_singleton] at this; exact hzx this
      · intro hzT
        by_cases hzS : z ∈ S
        · right; exact ⟨fun h => hxT (h ▸ hzT), hzS⟩
        · left
          have : z ∈ T \ S := mem_sdiff.mpr ⟨hzT, hzS⟩
          rw [hy_eq, mem_singleton] at this; exact this
    have hsub : (⟨insert y (S.erase x), by rw [hTeq]; exact hT⟩ : KSub n k) = (ksubEquiv n k).symm v :=
      Subtype.ext hTeq
    rw [hsub, Equiv.apply_symm_apply]

/-- Karger + Mader sandwich bound for every half-connected Johnson graph `J(n, k)`. -/
theorem half_johnsonGraph_bound {n k : ℕ} (hk : k ≤ n)
    (hhalf : IsHalfConnected (johnsonGraph n k)) :
    2 ^ (k * (n - k) + 1) ≤ (k * (n - k) + 2) * (n.choose k) ^ 2 := by
  have hn2 := half_connected_two_le_order hhalf
  let u₀ : Fin (n.choose k) := ⟨0, by omega⟩
  have h := (half_vertexTransitive_deg_sandwich (johnsonGraph_vertexTransitive n k) hhalf u₀).2
  rwa [johnsonGraph_degree hk u₀] at h

private lemma choose_le_two_pow (n k : ℕ) : n.choose k ≤ 2 ^ n := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => exact Nat.one_le_two_pow
    | succ k =>
      rw [Nat.choose_succ_succ, pow_succ', Nat.succ_eq_add_one]
      have h1 := ih k
      have h2 := ih (k + 1)
      omega

private lemma johnson_k2_bound_false :
    ∀ n : ℕ, 9 ≤ n → (2 * (n - 2) + 2) * (n.choose 2) ^ 2 < 2 ^ (2 * (n - 2) + 1) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro h9
    by_cases hbase : n < 9
    · have : n = 8 := by omega
      subst this; decide
    · have hih := ih (by omega)
      have hch : (n + 1).choose 2 = n * (n + 1) / 2 := by
        rw [Nat.choose_two_right]; simp [mul_comm]
      have hch0 : n.choose 2 = n * (n - 1) / 2 := Nat.choose_two_right n
      have hpow : 2 ^ (2 * (n + 1 - 2) + 1) = 4 * 2 ^ (2 * (n - 2) + 1) := by
        rw [show 2 * (n + 1 - 2) + 1 = (2 * (n - 2) + 1) + 2 by omega, pow_add]; ring
      have hstep : (2 * (n + 1 - 2) + 2) * ((n + 1).choose 2) ^ 2 ≤
          4 * ((2 * (n - 2) + 2) * (n.choose 2) ^ 2) := by
        -- Compare via (n+1) * (n-1) and 2 * (n-1) >= n+1
        have hch_le : 2 * (n + 1).choose 2 ≤ 3 * n.choose 2 := by
          have h1 : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
          have h2 : 2 ∣ n * (n - 1) := by
            have := Nat.even_mul_succ_self (n - 1)
            rw [show n - 1 + 1 = n by omega, mul_comm] at this
            exact this.two_dvd
          have hm1 : 2 * (n + 1).choose 2 = n * (n + 1) := by
            rw [hch]; exact Nat.mul_div_cancel' h1
          have hm0 : 2 * n.choose 2 = n * (n - 1) := by
            rw [hch0]; exact Nat.mul_div_cancel' h2
          have h2x : 2 * (2 * (n + 1).choose 2) ≤ 2 * (3 * n.choose 2) := by
            calc
              2 * (2 * (n + 1).choose 2) = 2 * (n * (n + 1)) := by rw [hm1]
              _ ≤ 3 * (n * (n - 1)) := by
                have : 2 * (n + 1) ≤ 3 * (n - 1) := by omega
                calc 2 * (n * (n + 1)) = n * (2 * (n + 1)) := by ring
                  _ ≤ n * (3 * (n - 1)) := Nat.mul_le_mul_left n this
                  _ = 3 * (n * (n - 1)) := by ring
              _ = 3 * (2 * n.choose 2) := by rw [hm0]
              _ = 2 * (3 * n.choose 2) := by ring
          omega
        have hsq : 4 * ((n + 1).choose 2) ^ 2 ≤ 9 * (n.choose 2) ^ 2 := by
          have := Nat.pow_le_pow_left hch_le 2
          rw [mul_pow, mul_pow] at this; exact this
        have hd_le : 9 * (2 * (n + 1 - 2) + 2) ≤ 16 * (2 * (n - 2) + 2) := by omega
        have hcomb : 4 * ((2 * (n + 1 - 2) + 2) * ((n + 1).choose 2) ^ 2) ≤
            4 * (4 * ((2 * (n - 2) + 2) * (n.choose 2) ^ 2)) := by
          calc
            4 * ((2 * (n + 1 - 2) + 2) * ((n + 1).choose 2) ^ 2)
                = (2 * (n + 1 - 2) + 2) * (4 * ((n + 1).choose 2) ^ 2) := by ring
            _ ≤ (2 * (n + 1 - 2) + 2) * (9 * (n.choose 2) ^ 2) := Nat.mul_le_mul_left _ hsq
            _ = (9 * (2 * (n + 1 - 2) + 2)) * (n.choose 2) ^ 2 := by ring
            _ ≤ (16 * (2 * (n - 2) + 2)) * (n.choose 2) ^ 2 := Nat.mul_le_mul_right _ hd_le
            _ = 4 * (4 * ((2 * (n - 2) + 2) * (n.choose 2) ^ 2)) := by ring
        omega
      rw [hpow]; omega

/-- Every half-connected triangular graph `T(n) = L(K_n) = J(n, 2)` satisfies `n ≤ 8`. -/
theorem half_triangularGraph_order_le_8 {n : ℕ}
    (hhalf : IsHalfConnected (johnsonGraph n 2)) : n ≤ 8 := by
  by_contra hgt
  have hn9 : 9 ≤ n := by omega
  have hb := half_johnsonGraph_bound (by omega : 2 ≤ n) hhalf
  have hlt := johnson_k2_bound_false n hn9
  omega

private lemma johnson_k3_bound_false :
    ∀ n : ℕ, 8 ≤ n → (3 * (n - 3) + 2) * (n.choose 3) ^ 2 < 2 ^ (3 * (n - 3) + 1) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro h8
    by_cases hbase : n < 8
    · have : n = 7 := by omega
      subst this; decide
    · have hih := ih (by omega)
      have hpow : 2 ^ (3 * (n + 1 - 3) + 1) = 8 * 2 ^ (3 * (n - 3) + 1) := by
        rw [show 3 * (n + 1 - 3) + 1 = (3 * (n - 3) + 1) + 3 by omega, pow_add]; ring
      have hch_rel : (n - 2) * (n + 1).choose 3 = (n + 1) * n.choose 3 := by
        -- Standard identity: (n+1) * C(n, 3) = (n-2) * C(n+1, 3)
        have hmul : (n + 1).choose 3 * 6 = (n + 1) * n * (n - 1) := by
          have := Nat.choose_mul_factorial_mul_factorial (by omega : 3 ≤ n + 1)
          have hfac : (n + 1).factorial = (n + 1) * n * (n - 1) * (n - 2).factorial := by
            obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
            simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega, Nat.factorial_succ]
            ring
          rw [show n + 1 - 3 = n - 2 by omega, hfac, show (3 : ℕ).factorial = 6 by decide] at this
          exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (n - 2)) (by linarith)
        have hmul0 : n.choose 3 * 6 = n * (n - 1) * (n - 2) := by
          have := Nat.choose_mul_factorial_mul_factorial (by omega : 3 ≤ n)
          have hfac : n.factorial = n * (n - 1) * (n - 2) * (n - 3).factorial := by
            obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
            simp only [Nat.add_sub_cancel, show m + 3 - 1 = m + 2 by omega,
              show m + 3 - 2 = m + 1 by omega, Nat.factorial_succ]
            ring
          rw [hfac, show (3 : ℕ).factorial = 6 by decide] at this
          exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (n - 3)) (by linarith)
        have h6 : (n - 2) * (n + 1).choose 3 * 6 = (n + 1) * n.choose 3 * 6 := by
          calc
            (n - 2) * (n + 1).choose 3 * 6 = (n - 2) * ((n + 1).choose 3 * 6) := by ring
            _ = (n - 2) * ((n + 1) * n * (n - 1)) := by rw [hmul]
            _ = (n + 1) * (n * (n - 1) * (n - 2)) := by ring
            _ = (n + 1) * (n.choose 3 * 6) := by rw [hmul0]
            _ = (n + 1) * n.choose 3 * 6 := by ring
        omega
      have hch_le : 2 * (n + 1).choose 3 ≤ 3 * n.choose 3 := by
        have : 2 * ((n - 2) * (n + 1).choose 3) ≤ 3 * ((n - 2) * n.choose 3) := by
          rw [hch_rel]
          have hlin : 2 * (n + 1) ≤ 3 * (n - 2) := by omega
          calc 2 * ((n + 1) * n.choose 3) = (2 * (n + 1)) * n.choose 3 := by ring
            _ ≤ (3 * (n - 2)) * n.choose 3 := Nat.mul_le_mul_right _ hlin
            _ = 3 * ((n - 2) * n.choose 3) := by ring
        have hpos : 0 < n - 2 := by omega
        exact Nat.le_of_mul_le_mul_left (by linarith) hpos
      have hsq : 4 * ((n + 1).choose 3) ^ 2 ≤ 9 * (n.choose 3) ^ 2 := by
        have := Nat.pow_le_pow_left hch_le 2
        rw [mul_pow, mul_pow] at this; exact this
      have hd_le : 9 * (3 * (n + 1 - 3) + 2) ≤ 32 * (3 * (n - 3) + 2) := by omega
      have hstep : (3 * (n + 1 - 3) + 2) * ((n + 1).choose 3) ^ 2 ≤
          8 * ((3 * (n - 3) + 2) * (n.choose 3) ^ 2) := by
        have hcomb : 4 * ((3 * (n + 1 - 3) + 2) * ((n + 1).choose 3) ^ 2) ≤
            4 * (8 * ((3 * (n - 3) + 2) * (n.choose 3) ^ 2)) := by
          calc
            4 * ((3 * (n + 1 - 3) + 2) * ((n + 1).choose 3) ^ 2)
                = (3 * (n + 1 - 3) + 2) * (4 * ((n + 1).choose 3) ^ 2) := by ring
            _ ≤ (3 * (n + 1 - 3) + 2) * (9 * (n.choose 3) ^ 2) := Nat.mul_le_mul_left _ hsq
            _ = (9 * (3 * (n + 1 - 3) + 2)) * (n.choose 3) ^ 2 := by ring
            _ ≤ (32 * (3 * (n - 3) + 2)) * (n.choose 3) ^ 2 := Nat.mul_le_mul_right _ hd_le
            _ = 4 * (8 * ((3 * (n - 3) + 2) * (n.choose 3) ^ 2)) := by ring
        omega
      rw [hpow]; omega

private lemma pow2_gt_lin_of_ge_10 : ∀ t : ℕ, 10 ≤ t → t * t + 2 < 2 ^ t := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro h10
    by_cases hbase : t < 10
    · have : t = 9 := by omega
      subst this; decide
    · have hih := ih (by omega)
      rw [pow_succ']
      have ht10 : 10 ≤ t := by omega
      nlinarith

/-- Complete finite classification of all Johnson graphs `J(n, k)` (`2 ≤ k ≤ n - k`):
every half-connected Johnson graph satisfies `k ≤ 3` and `n ≤ 8` (leaving at most 7
graphs in all of `(n, k)`). -/
theorem half_johnsonGraph_order_le_8 {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n - k)
    (hhalf : IsHalfConnected (johnsonGraph n k)) :
    k ≤ 3 ∧ n ≤ 8 := by
  have hb := half_johnsonGraph_bound (by omega : k ≤ n) hhalf
  by_cases hk4 : 4 ≤ k
  · exfalso
    by_cases hn12 : 12 ≤ n
    · -- For k ≥ 4, k ≤ n - k, n ≥ 12: d = k*(n-k) ≥ 4*(n-4) ≥ 2n + 8, while C(n,k)^2 ≤ 2^(2n).
      have hd_ge : 4 * (n - 4) ≤ k * (n - k) := by
        have : 4 * (n - 4) + (k - 4) * (n - k - 4) = k * (n - k) := by
          zify [show 4 ≤ n by omega, show 4 ≤ k by omega, show 4 ≤ n - k by omega, show k ≤ n by omega]
          ring
        omega
      have hd_2n : 2 * n + 8 ≤ k * (n - k) := by omega
      have hch := choose_le_two_pow n k
      have hV2 : (n.choose k) ^ 2 ≤ 2 ^ (2 * n) := by
        calc (n.choose k) ^ 2 ≤ (2 ^ n) ^ 2 := Nat.pow_le_pow_left hch 2
          _ = 2 ^ (2 * n) := by rw [← pow_mul, mul_comm]
      have hd_le_sq : k * (n - k) ≤ n * n := Nat.mul_le_mul (by omega) (Nat.sub_le n k)
      -- Split 2^(d+1) = 2^(d+1 - 2n) * 2^(2n); since d+1 - 2n ≥ 9 and in fact d ≥ 4(n-4):
      -- Even simpler: let t = d + 1 - 2*n ≥ 9; need d + 2 < 2^t.
      -- For n ≥ 13: t = d + 1 - 2n ≥ 2n - 15 ≥ 11 and d + 2 ≤ n^2 + 2; for n = 12: d ≥ 32, t ≥ 9, d ≤ 36, 38 < 512!
      have hgt : k * (n - k) + 2 < 2 ^ (k * (n - k) + 1 - 2 * n) := by
        let d := k * (n - k)
        change d + 2 < 2 ^ (d + 1 - 2 * n)
        have hd_pos : 2 * n + 8 ≤ d := hd_2n
        by_cases hn16 : 16 ≤ n
        · -- Here d ≥ 4*(n - 4) = 2n + (2n - 16) ≥ 2n + 16; wait t = d + 1 - 2n ≥ 2n - 15 ≥ n + 1!
          have ht_ge : n + 1 ≤ d + 1 - 2 * n := by omega
          have hpow_ge : 2 ^ (n + 1) ≤ 2 ^ (d + 1 - 2 * n) := Nat.pow_le_pow_right (by decide) ht_ge
          have h10 := pow2_gt_lin_of_ge_10 (n + 1) (by omega)
          have hsq_le : d + 2 ≤ (n + 1) * (n + 1) + 2 := by
            have : d ≤ n * n := hd_le_sq
            nlinarith
          omega
        · -- 12 ≤ n ≤ 15: d ≤ n^2 / 4 ≤ 56, while t = d + 1 - 2n ≥ 9, 2^9 = 512 > 58!
          have ht9 : 9 ≤ d + 1 - 2 * n := by omega
          have h512 : 512 ≤ 2 ^ (d + 1 - 2 * n) :=
            le_trans (by decide : 512 ≤ 2 ^ 9) (Nat.pow_le_pow_right (by decide) ht9)
          have hd_ub : d ≤ 15 * 15 := Nat.mul_le_mul (by omega) (by omega)
          omega
      have hmul_lt : (k * (n - k) + 2) * (n.choose k) ^ 2 < 2 ^ (k * (n - k) + 1) := by
        calc
          (k * (n - k) + 2) * (n.choose k) ^ 2
              ≤ (k * (n - k) + 2) * 2 ^ (2 * n) := Nat.mul_le_mul_left _ hV2
          _ < 2 ^ (k * (n - k) + 1 - 2 * n) * 2 ^ (2 * n) :=
              Nat.mul_lt_mul_of_pos_right hgt (Nat.two_pow_pos _)
          _ = 2 ^ (k * (n - k) + 1) := by rw [← pow_add]; congr 1; omega
      omega
    · -- 8 ≤ n ≤ 11 and 4 ≤ k ≤ n/2: only 6 concrete pairs (n, k)!
      have hfin : ∀ a : Fin 12, ∀ b : Fin 6,
          4 ≤ b.val → 2 * b.val ≤ a.val →
          (b.val * (a.val - b.val) + 2) * (a.val.choose b.val) ^ 2 < 2 ^ (b.val * (a.val - b.val) + 1) := by
        decide
      have hlt := hfin ⟨n, by omega⟩ ⟨k, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      dsimp only at hlt
      omega
  · rcases (show k = 2 ∨ k = 3 by omega) with rfl | rfl
    · exact ⟨by omega, half_triangularGraph_order_le_8 hhalf⟩
    · refine ⟨by omega, ?_⟩
      by_contra hgt
      have := johnson_k3_bound_false n (by omega)
      omega

/-! ### Part 4: Complete finite classification of all Kneser graphs `KG(n, k)` -/

/-- The Kneser graph `KG(n, k)` on `Fin (n.choose k)`: two `k`-subsets of `Fin n`
are adjacent iff they are disjoint. -/
noncomputable def kneserGraph (n k : ℕ) : SimpleGraph (Fin (n.choose k)) where
  Adj u v := Disjoint ((ksubEquiv n k).symm u).1 ((ksubEquiv n k).symm v).1 ∧
    ((ksubEquiv n k).symm u).1 ≠ ((ksubEquiv n k).symm v).1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

/-- Every Kneser graph `KG(n, k)` is vertex-transitive. -/
theorem kneserGraph_vertexTransitive (n k : ℕ) :
    IsVertexTransitive (kneserGraph n k) := by
  intro u v
  obtain ⟨σ, hσ⟩ := exists_perm_map_finset
    ((ksubEquiv n k).symm u).1 ((ksubEquiv n k).symm v).1
    ((ksubEquiv n k).symm u).2 ((ksubEquiv n k).symm v).2
  let mapK : KSub n k ≃ KSub n k :=
    { toFun := fun S => ⟨S.1.map σ.toEmbedding, by rw [Finset.card_map, S.2]⟩
      invFun := fun S => ⟨S.1.map σ.symm.toEmbedding, by rw [Finset.card_map, S.2]⟩
      left_inv := fun S => Subtype.ext (by ext x; simp)
      right_inv := fun S => Subtype.ext (by ext x; simp) }
  let φ : Equiv.Perm (Fin (n.choose k)) :=
    ((ksubEquiv n k).symm.trans mapK).trans (ksubEquiv n k)
  refine ⟨{ toEquiv := φ, map_rel_iff' := ?_ }, ?_⟩
  · intro a b
    simp only [kneserGraph, φ, Equiv.trans_apply, Equiv.symm_apply_apply, mapK, Equiv.coe_fn_mk]
    have hdisj : Disjoint (((ksubEquiv n k).symm a).1.map σ.toEmbedding)
        (((ksubEquiv n k).symm b).1.map σ.toEmbedding) ↔
        Disjoint ((ksubEquiv n k).symm a).1 ((ksubEquiv n k).symm b).1 := by
      simp only [Finset.disjoint_left, mem_map, Equiv.coe_toEmbedding]
      constructor
      · intro h x hxa hxb; exact h ⟨x, hxa, rfl⟩ ⟨x, hxb, rfl⟩
      · rintro h _ ⟨x, hxa, rfl⟩ ⟨y, hyb, heq⟩; exact h hxa ((σ.injective heq) ▸ hyb)
    have hne : ((ksubEquiv n k).symm a).1.map σ.toEmbedding ≠
        ((ksubEquiv n k).symm b).1.map σ.toEmbedding ↔
        ((ksubEquiv n k).symm a).1 ≠ ((ksubEquiv n k).symm b).1 := by
      constructor
      · intro h he; exact h (by rw [he])
      · intro h he; exact h (Finset.map_injective σ.toEmbedding he)
    rw [hdisj, hne]
  · change φ u = v
    simp only [φ, Equiv.trans_apply, mapK, Equiv.coe_fn_mk]
    have hsub : (⟨((ksubEquiv n k).symm u).1.map σ.toEmbedding, by rw [Finset.card_map]; exact ((ksubEquiv n k).symm u).2⟩ : KSub n k) =
        (ksubEquiv n k).symm v := Subtype.ext hσ
    rw [hsub, Equiv.apply_symm_apply]

/-- Every vertex of the Kneser graph `KG(n, k)` (`1 ≤ k ≤ n`) has degree `(n - k).choose k`. -/
theorem kneserGraph_degree {n k : ℕ} (hk1 : 1 ≤ k) (_hkn : k ≤ n) (u : Fin (n.choose k)) :
    (kneserGraph n k).degree u = (n - k).choose k := by
  let S := ((ksubEquiv n k).symm u).1
  have hS : S.card = k := ((ksubEquiv n k).symm u).2
  have hSc : Sᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hS]
  rw [← card_neighborFinset_eq_degree, ← hSc, ← Finset.card_powersetCard]
  symm
  refine Finset.card_bij
    (fun T hT => ksubEquiv n k ⟨T, (Finset.mem_powersetCard.mp hT).2⟩) ?_ ?_ ?_
  · intro T hT
    have ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
    rw [mem_neighborFinset]
    simp only [kneserGraph, Equiv.symm_apply_apply]
    have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun x hxS hxT =>
      (mem_compl.mp (hTsub hxT)) hxS
    refine ⟨hdisj, fun heq => ?_⟩
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact (Finset.disjoint_left.mp hdisj hx) (heq ▸ hx)
  · intro T₁ _ T₂ _ hEq
    exact congrArg Subtype.val ((ksubEquiv n k).injective hEq)
  · intro v hv
    have hadj : (kneserGraph n k).Adj u v := (mem_neighborFinset _ _ _).mp hv
    set T := ((ksubEquiv n k).symm v).1
    have hTcard : T.card = k := ((ksubEquiv n k).symm v).2
    have hTsub : T ⊆ Sᶜ := fun x hxT => mem_compl.mpr fun hxS =>
      Finset.disjoint_left.mp hadj.1 hxS hxT
    refine ⟨T, Finset.mem_powersetCard.mpr ⟨hTsub, hTcard⟩, ?_⟩
    exact Equiv.apply_symm_apply (ksubEquiv n k) v

/-- Two-sided double-logarithmic sandwich for every half-connected Kneser graph `KG(n, k)`. -/
theorem half_kneserGraph_sandwich {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hhalf : IsHalfConnected (kneserGraph n k)) :
    n.choose k < ((n - k).choose k + 1) * 2 ^ ((n - k).choose k) ∧
      2 ^ ((n - k).choose k + 1) ≤ ((n - k).choose k + 2) * (n.choose k) ^ 2 := by
  have hn2 := half_connected_two_le_order hhalf
  let u₀ : Fin (n.choose k) := ⟨0, by omega⟩
  have h := half_vertexTransitive_deg_sandwich (kneserGraph_vertexTransitive n k) hhalf u₀
  rwa [kneserGraph_degree hk1 hkn u₀] at h

private lemma oddGraph_lower_fails :
    ∀ k : ℕ, 5 ≤ k → (k + 2) * 2 ^ (k + 1) ≤ (2 * k + 1).choose k := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro h5
    by_cases hbase : k < 5
    · have : k = 4 := by omega
      subst this; decide
    · have hih := ih (by omega)
      -- Identity: (k + 2) * C(2k+3, k+1) = 2 * (2k + 3) * C(2k+1, k)
      have hrel : (k + 2) * (2 * k + 3).choose (k + 1) = 2 * (2 * k + 3) * (2 * k + 1).choose k := by
        have h1 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 2 * k + 3 by omega)
        have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k + 1 by omega)
        rw [show 2 * k + 3 - (k + 1) = k + 2 by omega] at h1
        rw [show 2 * k + 1 - k = k + 1 by omega] at h2
        have hf1 : (2 * k + 3).factorial = (2 * k + 3) * (2 * k + 2) * (2 * k + 1).factorial := by
          rw [show 2 * k + 3 = (2 * k + 2) + 1 by omega, Nat.factorial_succ,
            show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.factorial_succ]; ring
        have hf2 : (k + 2).factorial = (k + 2) * (k + 1).factorial := Nat.factorial_succ (k + 1)
        have hf3 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
        have htot : (k + 2) * (2 * k + 3).choose (k + 1) * ((k + 1) * k.factorial * (k + 1).factorial) =
            2 * (2 * k + 3) * (2 * k + 1).choose k * ((k + 1) * k.factorial * (k + 1).factorial) := by
          calc
            (k + 2) * (2 * k + 3).choose (k + 1) * ((k + 1) * k.factorial * (k + 1).factorial)
                = (2 * k + 3).choose (k + 1) * (k + 1).factorial * (k + 2).factorial := by
                  rw [hf2, hf3]; ring
            _ = (2 * k + 3).factorial := h1
            _ = (2 * k + 3) * (2 * k + 2) * (2 * k + 1).factorial := hf1
            _ = (2 * k + 3) * (2 * k + 2) * ((2 * k + 1).choose k * k.factorial * (k + 1).factorial) := by rw [h2]
            _ = 2 * (2 * k + 3) * (2 * k + 1).choose k * ((k + 1) * k.factorial * (k + 1).factorial) := by ring
        have hpos : 0 < (k + 1) * k.factorial * (k + 1).factorial :=
          Nat.mul_pos (Nat.mul_pos (by omega) (Nat.factorial_pos k)) (Nat.factorial_pos (k + 1))
        exact Nat.eq_of_mul_eq_mul_right hpos htot
      have hstep : (k + 2) * ((k + 3) * 2 ^ (k + 2)) ≤ (k + 2) * (2 * k + 3).choose (k + 1) := by
        rw [hrel, show k + 2 = (k + 1) + 1 by omega, pow_succ']
        have hlin : (k + 2) * (k + 3) ≤ (2 * k + 3) * (k + 2) := by nlinarith
        calc
          (k + 2) * ((k + 3) * (2 * 2 ^ (k + 1))) = 2 * ((k + 2) * (k + 3)) * 2 ^ (k + 1) := by ring
          _ ≤ 2 * ((2 * k + 3) * (k + 2)) * 2 ^ (k + 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hlin)
          _ = 2 * (2 * k + 3) * ((k + 2) * 2 ^ (k + 1)) := by ring
          _ ≤ 2 * (2 * k + 3) * (2 * k + 1).choose k := Nat.mul_le_mul_left _ hih
      exact Nat.le_of_mul_le_mul_left hstep (by omega)

/-- Every half-connected odd graph `O_{k+1} = KG(2k + 1, k)` (`k ≥ 2`) satisfies `k ≤ 4`
(excluded by the LOWER bound of our vertex-transitive double-logarithmic sandwich). -/
theorem half_oddGraph_le_4 {k : ℕ} (_hk2 : 2 ≤ k)
    (hhalf : IsHalfConnected (kneserGraph (2 * k + 1) k)) : k ≤ 4 := by
  by_contra hgt
  have hlo := (half_kneserGraph_sandwich (by omega) (by omega) hhalf).1
  rw [show 2 * k + 1 - k = k + 1 by omega, Nat.choose_succ_self_right] at hlo
  have hfail := oddGraph_lower_fails k (by omega)
  rw [show k + 1 + 1 = k + 2 by omega] at hlo
  omega

private lemma choose_ge_choose_two {m k : ℕ} (hk2 : 2 ≤ k) (hmk : k + 2 ≤ m) :
    m * (m - 1) / 2 ≤ m.choose k := by
  rw [← Nat.choose_two_right]
  have hsym : m.choose (m - k) = m.choose k := Nat.choose_symm (by omega)
  -- Either k ≤ m/2 (so 2 ≤ k ≤ m/2) or m - k ≤ m/2 (so 2 ≤ m - k ≤ m/2)
  have hmono : ∀ a b : ℕ, a ≤ b → 2 * b ≤ m → m.choose a ≤ m.choose b := by
    intro a b hab hb
    induction hab with
    | refl => exact le_rfl
    | @step j hj ih =>
      refine ih (by omega) |>.trans ?_
      have h1 := Nat.choose_succ_right_eq m j
      -- C(m, j+1) * (j+1) = C(m, j) * (m - j), and j+1 ≤ m - j since 2*(j+1) ≤ m
      have hge : j + 1 ≤ m - j := by omega
      have hmul : m.choose j * (j + 1) ≤ m.choose (j + 1) * (j + 1) := by
        rw [h1]; exact Nat.mul_le_mul_left _ hge
      exact Nat.le_of_mul_le_mul_right hmul (by omega)
  by_cases hhalf : 2 * k ≤ m
  · exact hmono 2 k hk2 hhalf
  · rw [← hsym]; exact hmono 2 (m - k) (by omega) (by omega)

/-- Every half-connected Kneser graph `KG(n, 2)` (`n ≥ 5`) satisfies `n ≤ 7`. -/
theorem half_kneserGraph_k2_le_7 {n : ℕ} (_hn5 : 5 ≤ n)
    (hhalf : IsHalfConnected (kneserGraph n 2)) : n ≤ 7 := by
  by_contra hgt
  have hn8 : 8 ≤ n := by omega
  have hb := (half_kneserGraph_sandwich (by decide) (by omega) hhalf).2
  -- d = C(n-2, 2) = (n-2)(n-3)/2, V = C(n, 2) = n(n-1)/2 ≤ 2^n.
  -- Prove (d + 2) * V^2 < 2^(d + 1) for all n ≥ 8 by induction!
  have hfail : ∀ m : ℕ, 8 ≤ m →
      ((m - 2).choose 2 + 2) * (m.choose 2) ^ 2 < 2 ^ ((m - 2).choose 2 + 1) := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro h8
      by_cases hbase : m < 8
      · have : m = 7 := by omega
        subst this; decide
      · have hih := ih (by omega)
        -- (m - 1).choose 2 = (m - 2).choose 2 + (m - 2), so 2^d increases by factor 2^(m-2) ≥ 64!
        have hd_step : (m + 1 - 2).choose 2 = (m - 2).choose 2 + (m - 2) := by
          rw [show m + 1 - 2 = (m - 2) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right]; ring
        have hch_le : 2 * (m + 1).choose 2 ≤ 3 * m.choose 2 := by
          have h1 : 2 ∣ (m + 1) * m := by rw [mul_comm]; exact (Nat.even_mul_succ_self m).two_dvd
          have h2 : 2 ∣ m * (m - 1) := by
            have := Nat.even_mul_succ_self (m - 1)
            rw [show m - 1 + 1 = m by omega, mul_comm] at this; exact this.two_dvd
          have hm1 : 2 * (m + 1).choose 2 = (m + 1) * m := by
            rw [Nat.choose_two_right, show m + 1 - 1 = m by omega]; exact Nat.mul_div_cancel' h1
          have hm0 : 2 * m.choose 2 = m * (m - 1) := by
            rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' h2
          have h2x : 2 * (2 * (m + 1).choose 2) ≤ 2 * (3 * m.choose 2) := by
            calc
              2 * (2 * (m + 1).choose 2) = 2 * ((m + 1) * m) := by rw [hm1]
              _ ≤ 3 * (m * (m - 1)) := by
                have : 2 * (m + 1) ≤ 3 * (m - 1) := by omega
                calc 2 * ((m + 1) * m) = m * (2 * (m + 1)) := by ring
                  _ ≤ m * (3 * (m - 1)) := Nat.mul_le_mul_left m this
                  _ = 3 * (m * (m - 1)) := by ring
              _ = 3 * (2 * m.choose 2) := by rw [hm0]
              _ = 2 * (3 * m.choose 2) := by ring
          omega
        have hsq : 4 * ((m + 1).choose 2) ^ 2 ≤ 9 * (m.choose 2) ^ 2 := by
          have := Nat.pow_le_pow_left hch_le 2
          rw [mul_pow, mul_pow] at this; exact this
        have hd_ge : 15 ≤ (m - 2).choose 2 := by
          have h1 : 6 ≤ m - 2 := by omega
          have h2 := Nat.choose_le_choose 2 h1
          exact le_trans (by decide : 15 ≤ Nat.choose 6 2) h2
        have hd_rat : (m + 1 - 2).choose 2 + 2 ≤ 2 * ((m - 2).choose 2 + 2) := by
          rw [hd_step, Nat.choose_two_right]
          have hm8 : 8 ≤ m := by omega
          have h2 : 2 * (m - 2) ≤ (m - 2) * (m - 2 - 1) := by
            have : 5 ≤ m - 2 - 1 := by omega
            calc 2 * (m - 2) = (m - 2) * 2 := by ring
              _ ≤ (m - 2) * (m - 2 - 1) := Nat.mul_le_mul_left _ (by omega)
          omega
        have h64 : 64 ≤ 2 ^ (m - 2) :=
          le_trans (by decide : 64 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by decide) (by omega))
        have hcomb : 4 * (((m + 1 - 2).choose 2 + 2) * ((m + 1).choose 2) ^ 2) ≤
            4 * (64 * (((m - 2).choose 2 + 2) * (m.choose 2) ^ 2)) := by
          calc
            4 * (((m + 1 - 2).choose 2 + 2) * ((m + 1).choose 2) ^ 2)
                = ((m + 1 - 2).choose 2 + 2) * (4 * ((m + 1).choose 2) ^ 2) := by ring
            _ ≤ (2 * ((m - 2).choose 2 + 2)) * (9 * (m.choose 2) ^ 2) := Nat.mul_le_mul hd_rat hsq
            _ = 18 * (((m - 2).choose 2 + 2) * (m.choose 2) ^ 2) := by ring
            _ ≤ 256 * (((m - 2).choose 2 + 2) * (m.choose 2) ^ 2) := Nat.mul_le_mul_right _ (by decide)
            _ = 4 * (64 * (((m - 2).choose 2 + 2) * (m.choose 2) ^ 2)) := by ring
        rw [hd_step, show (m - 2).choose 2 + (m - 2) + 1 = ((m - 2).choose 2 + 1) + (m - 2) by omega, pow_add]
        have hlt64 : 64 * (((m - 2).choose 2 + 2) * (m.choose 2) ^ 2) <
            2 ^ ((m - 2).choose 2 + 1) * 2 ^ (m - 2) := by
          calc
            64 * (((m - 2).choose 2 + 2) * (m.choose 2) ^ 2)
                < 64 * 2 ^ ((m - 2).choose 2 + 1) := Nat.mul_lt_mul_of_pos_left hih (by decide)
            _ = 2 ^ ((m - 2).choose 2 + 1) * 64 := by ring
            _ ≤ 2 ^ ((m - 2).choose 2 + 1) * 2 ^ (m - 2) := Nat.mul_le_mul_left _ h64
        rw [hd_step] at hcomb
        omega
  have := hfail n hn8
  omega

private lemma kneser_large_m_fails {n k : ℕ} (hk2 : 2 ≤ k) (hmk : k + 2 ≤ n - k)
    (hm10 : 10 ≤ n - k) :
    ((n - k).choose k + 2) * (n.choose k) ^ 2 < 2 ^ ((n - k).choose k + 1) := by
  let m := n - k
  let d := m.choose k
  have hd_ge : m * (m - 1) / 2 ≤ d := choose_ge_choose_two hk2 hmk
  have hn_le : n ≤ 2 * m - 2 := by omega
  have hV2 : (n.choose k) ^ 2 ≤ 2 ^ (4 * m - 4) := by
    have hch := choose_le_two_pow n k
    calc (n.choose k) ^ 2 ≤ (2 ^ n) ^ 2 := Nat.pow_le_pow_left hch 2
      _ = 2 ^ (2 * n) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (4 * m - 4) := Nat.pow_le_pow_right (by decide) (by omega)
  -- For m ≥ 10: d ≥ m(m-1)/2 ≥ 4m + 5, AND d ≤ 2^m!
  -- Actually we need d + 2 < 2^(d + 1 - (4m - 4)) = 2^(d + 5 - 4m)!
  -- Notice for ANY d ≥ 4m + 5, let t = d + 5 - 4m ≥ 10; wait we only know d ≤ 2^m, could d + 2 ≥ 2^(d+5-4m)?
  -- NO! Because f(d) = 2^(d+5-4m) - (d+2) is STRICTLY INCREASING in d for d ≥ 4m + 5!!
  -- Even simpler: d + 5 - 4m ≥ 10, AND for ANY x ≥ 4m + 5, 2^(x + 5 - 4m) > x + 2 whenever 2^10 > 4m + 7?
  -- Wait: for huge m (e.g. m = 1000), 4m + 7 = 4007 > 1024, BUT d ≥ m(m-1)/2 = 499500 >> 4m!!
  -- So d + 5 - 4m ≥ m(m-1)/2 + 5 - 4m!
  -- Even cleaner: prove for ALL d ≥ m(m-1)/2 (and m ≥ 10): d + 2 < 2^(d + 5 - 4m)!
  -- First, check at d₀ = m(m-1)/2: t₀ = d₀ + 5 - 4m ≥ m (since m ≥ 10 => m(m-1)/2 ≥ 5m - 5 => t₀ ≥ m!! Wait m=10: 45+5-40=10=m!)
  -- And d₀ + 2 ≤ m^2/2 + 2 < 2^m ≤ 2^t₀ for all m ≥ 10 (by pow2_gt_lin_of_ge_10)!
  -- Second, for d ≥ d₀, increasing d by 1 doubles the RHS (adds ≥ 2^10 = 1024) while adding only 1 to LHS!
  have hd0_ge : 4 * m ≤ m * (m - 1) / 2 := by
    have : 8 * m ≤ m * (m - 1) := by
      have : 8 ≤ m - 1 := by omega
      calc 8 * m = m * 8 := by ring
        _ ≤ m * (m - 1) := Nat.mul_le_mul_left m this
    omega
  have ht0_ge : m ≤ m * (m - 1) / 2 + 5 - 4 * m := by
    have : 10 * m - 10 ≤ m * (m - 1) := by
      have h1 : 10 * (m - 1) ≤ m * (m - 1) := Nat.mul_le_mul_right (m - 1) hm10
      have h2 : 10 * m - 10 = 10 * (m - 1) := by omega
      omega
    omega
  have hstep_inc : ∀ x : ℕ, m * (m - 1) / 2 ≤ x → x + 2 < 2 ^ (x + 5 - 4 * m) := by
    intro x hx
    induction x with
    | zero => omega
    | succ x ih =>
      by_cases hbase : x < m * (m - 1) / 2
      · have hx_eq : x + 1 = m * (m - 1) / 2 := by omega
        rw [hx_eq]
        have h10 := pow2_gt_lin_of_ge_10 m hm10
        have hpow_ge : 2 ^ m ≤ 2 ^ (m * (m - 1) / 2 + 5 - 4 * m) :=
          Nat.pow_le_pow_right (by decide) ht0_ge
        have hle_m2 : m * (m - 1) / 2 + 2 ≤ m * m + 2 := by
          have : m * (m - 1) ≤ m * m := Nat.mul_le_mul_left m (Nat.sub_le m 1)
          omega
        omega
      · have hih := ih (by omega)
        have hsucc : x + 1 + 5 - 4 * m = (x + 5 - 4 * m) + 1 := by omega
        rw [hsucc, pow_succ']
        have hpos : 2 ≤ 2 ^ (x + 5 - 4 * m) :=
          le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
        omega
  have hgt := hstep_inc d hd_ge
  calc
    (d + 2) * (n.choose k) ^ 2 ≤ (d + 2) * 2 ^ (4 * m - 4) := Nat.mul_le_mul_left _ hV2
    _ < 2 ^ (d + 5 - 4 * m) * 2 ^ (4 * m - 4) := Nat.mul_lt_mul_of_pos_right hgt (Nat.two_pow_pos _)
    _ = 2 ^ (d + 1) := by rw [← pow_add]; congr 1; omega

/-- Complete finite classification of all Kneser graphs `KG(n, k)` (`k ≥ 2, n ≥ 2k + 1`):
every half-connected Kneser graph satisfies `k ≤ 5` and `n ≤ 12` (pinched from both sides
of the vertex-transitive double-logarithmic sandwich, leaving at most 8 graphs in all of
`(n, k)`). -/
theorem half_kneserGraph_finite {n k : ℕ} (hk2 : 2 ≤ k) (hn : 2 * k + 1 ≤ n)
    (hhalf : IsHalfConnected (kneserGraph n k)) :
    k ≤ 5 ∧ n ≤ 12 := by
  by_cases hodd : n = 2 * k + 1
  · subst hodd
    have hk4 := half_oddGraph_le_4 hk2 hhalf
    exact ⟨by omega, by omega⟩
  · have hmk : k + 2 ≤ n - k := by omega
    by_cases hm10 : 10 ≤ n - k
    · exfalso
      have hb := (half_kneserGraph_sandwich (by omega) (by omega) hhalf).2
      have hfail := kneser_large_m_fails hk2 hmk hm10
      omega
    · -- Now n - k ≤ 9 and k + 2 ≤ n - k, so k ≤ 7 and n ≤ 16!
      have hb := (half_kneserGraph_sandwich (by omega) (by omega) hhalf).2
      have hfin : ∀ a : Fin 17, ∀ b : Fin 8,
          2 ≤ b.val → 2 * b.val + 2 ≤ a.val → a.val - b.val ≤ 9 → ¬ (b.val ≤ 5 ∧ a.val ≤ 12) →
          ((a.val - b.val).choose b.val + 2) * (a.val.choose b.val) ^ 2 <
            2 ^ ((a.val - b.val).choose b.val + 1) := by
        decide
      by_contra hnot
      have hlt := hfin ⟨n, by omega⟩ ⟨k, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        (by dsimp; omega) (by dsimp; exact hnot)
      dsimp only at hlt
      omega

/-! ### Part 5: Exact order-7 half-connected witness (`n = 7, m = 13, C = 4096 = 2^12`) -/

/-- Adjacency predicate for the unique half-connected graph on `Fin 7` (the stellated
triangular prism `C_3 □ K_2 + 1` face / complement of the theta graph `Θ(2, 3, 3)`):
`13` edges, degree sequence `(4, 4, 3, 4, 4, 4, 3)`. -/
def half7Adj (u v : Fin 7) : Bool :=
  let a := u.val; let b := v.val
  let p := if a < b then (a, b) else (b, a)
  p == (0, 1) || p == (0, 4) || p == (0, 5) || p == (0, 6) ||
  p == (1, 3) || p == (1, 5) || p == (1, 6) ||
  p == (2, 3) || p == (2, 4) || p == (2, 6) ||
  p == (3, 4) || p == (3, 5) || p == (4, 5)

/-- The order-7 half-connected graph `half7Graph : SimpleGraph (Fin 7)`. -/
def half7Graph : SimpleGraph (Fin 7) where
  Adj u v := half7Adj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private lemma half7Graph_edge_card : half7Graph.edgeSet.ncard = 13 := by
  have hsum : ∑ v : Fin 7, half7Graph.degree v = 2 * half7Graph.edgeSet.ncard := by
    have h := half7Graph.sum_degrees_eq_twice_card_edges
    rw [edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h
    exact h
  have hdeg : ∑ v : Fin 7, half7Graph.degree v = 26 := by
    have h1 : ∀ v : Fin 7, half7Graph.degree v =
        (univ.filter (fun w : Fin 7 => half7Adj v w = true)).card := fun v => by
      rw [← card_neighborFinset_eq_degree]
      congr 1; ext w
      simp only [mem_neighborFinset, mem_filter, mem_univ, true_and]
      rfl
    rw [Finset.sum_congr rfl (fun v _ => h1 v)]
    decide
  omega

private def half7ETbl : List ℕ :=
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 2, 1, 1, 2, 3, 0, 1, 0, 2, 1, 2, 1, 3, 1, 2, 2, 4, 3, 4, 4, 6,
   0, 1, 1, 3, 0, 1, 1, 3, 1, 2, 3, 5, 2, 3, 4, 6, 1, 3, 2, 5, 2, 4, 3, 6, 3, 5, 5, 8, 5, 7, 7, 10,
   0, 1, 1, 3, 1, 2, 2, 4, 0, 1, 2, 4, 2, 3, 4, 6, 0, 2, 1, 4, 2, 4, 3, 6, 1, 3, 3, 6, 4, 6, 6, 9,
   0, 2, 2, 5, 1, 3, 3, 6, 1, 3, 4, 7, 3, 5, 6, 9, 1, 4, 3, 7, 3, 6, 5, 9, 3, 6, 6, 10, 6, 9, 9, 13]

private def half7DpTbl : List ℕ :=
  [0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 5, 4, 4, 4, 18,
   1, 1, 1, 4, 0, 0, 0, 0, 1, 1, 4, 14, 1, 1, 4, 14, 1, 4, 1, 14, 1, 4, 1, 14, 4, 14, 14, 134, 14,
   48, 48, 440, 1, 1, 1, 4, 1, 1, 1, 4, 0, 0, 1, 4, 1, 1, 5, 18, 0, 1, 0, 4, 1, 5, 1, 18, 0, 1, 1,
   18, 4, 18, 18, 198, 0, 1, 1, 14, 0, 1, 1, 14, 0, 1, 4, 48, 1, 6, 18, 182, 0, 4, 1, 48, 1, 18, 6,
   182, 0, 14, 14, 440, 14, 182, 182, 4096]

private lemma list_take_succ_getD (l : List ℕ) (k : ℕ) (hk : k < l.length) :
    l.take k ++ [l.getD k 0] = l.take (k + 1) := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a t ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [List.take_succ_cons, List.getD_cons_succ, List.cons_append]
      congr 1
      exact ih k (by simpa using hk)

private lemma dpBuild_eq_cert (n : ℕ) (eTbl cert : List ℕ)
    (hstep : ∀ k < cert.length, dpStep n eTbl (cert.take k) k = cert.getD k 0) :
    ∀ k ≤ cert.length, dpBuild n eTbl k = cert.take k := by
  intro k hk
  induction k with
  | zero => simp [dpBuild]
  | succ k ih =>
    simp only [dpBuild, ih (by omega), hstep k (by omega)]
    exact list_take_succ_getD cert k (by omega)

set_option maxRecDepth 4096 in
private lemma half7ETbl_eq : (List.range 128).map (edgeMaskCount 7 half7Adj) = half7ETbl := by
  decide

set_option maxRecDepth 8192 in
private lemma half7DpStep_ok :
    (List.finRange 128).all (fun k =>
      dpStep 7 half7ETbl (half7DpTbl.take k.val) k.val == half7DpTbl.getD k.val 0) = true := by
  decide

set_option maxRecDepth 4096 in
/-- Kernel-verified proof that `half7Graph` on `Fin 7` is half-connected
(`13` edges, `4096 = 2 ^ 12` connected spanning subgraphs). -/
theorem half7Graph_isHalfConnected : IsHalfConnected half7Graph := by
  unfold IsHalfConnected
  rw [half7Graph_edge_card, connCount_eq_dpConnCount half7Graph half7Adj (fun _ _ => Iff.rfl)]
  unfold dpConnCount
  have h128 : (2 : ℕ) ^ 7 = 128 := by decide
  rw [h128, half7ETbl_eq]
  dsimp only
  have hlen : half7DpTbl.length = 128 := by decide
  have hstep : ∀ k < half7DpTbl.length,
      dpStep 7 half7ETbl (half7DpTbl.take k) k = half7DpTbl.getD k 0 := by
    intro k hk
    have hlt : k < 128 := hlen ▸ hk
    have hall := List.all_eq_true.mp half7DpStep_ok ⟨k, hlt⟩ (List.mem_finRange ⟨k, hlt⟩)
    exact beq_iff_eq.mp hall
  rw [dpBuild_eq_cert 7 half7ETbl half7DpTbl hstep 128 (by omega)]
  decide

/-- There exists a half-connected simple graph of order `7` (combined with
`no_half_order_four`, `no_half_order_five`, and `no_half_order_six`, `7` is the exact
smallest non-complete half-connected graph order). -/
theorem exists_half_order_seven : ∃ G : SimpleGraph (Fin 7), IsHalfConnected G :=
  ⟨half7Graph, half7Graph_isHalfConnected⟩

#print axioms diam_two_order_le_one_add_mul
#print axioms regular_diam_two_moore_bound
#print axioms half_regular_diam_two_deg_le_21
#print axioms half_srg_order_le_442
#print axioms half_diam_two_bounded_ratio_bound
#print axioms ball_card_le_pow
#print axioms half_vertexTransitive_diam_moore_bound
#print axioms half_vertexTransitive_diam_three_bound
#print axioms johnsonGraph_vertexTransitive
#print axioms johnsonGraph_degree
#print axioms half_johnsonGraph_bound
#print axioms half_triangularGraph_order_le_8
#print axioms half_johnsonGraph_order_le_8
#print axioms kneserGraph_vertexTransitive
#print axioms kneserGraph_degree
#print axioms half_kneserGraph_sandwich
#print axioms half_oddGraph_le_4
#print axioms half_kneserGraph_k2_le_7
#print axioms half_kneserGraph_finite
#print axioms half7Graph_isHalfConnected
#print axioms exists_half_order_seven
end OMA.S_half_connected_spanning_subgraphs.DiameterMooreJohnsonKneser
