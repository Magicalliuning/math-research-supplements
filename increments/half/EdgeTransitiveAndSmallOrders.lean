import VertexTransitiveDirac
import BipartiteApex
import ReliabilityMonotonicity
import Mathlib.Algebra.BigOperators.Fin

/-! Edge-transitive dichotomy and double-logarithmic sandwich, universal
independent-set degree bound, complete multipartite and Turán obstructions,
exact 2-adic exclusion of `K_{a, 2, 2} = C_4 ∨ I_a`, verified subset-DP
connected-spanning-subgraph evaluator, and complete small-order classification
(`n ≤ 6`) without brute-force enumeration.

Main results:
* `connected_edgeTransitive_vt_or_bipartite`: every connected edge-transitive
  graph of order `n ≥ 2` is either vertex-transitive or bipartite.
* `half_edgeTransitive_isVertexTransitive` and `half_edgeTransitive_deg_sandwich`:
  every edge-transitive half-connected graph of order `n ≥ 3` is vertex-transitive,
  regular of some degree `d`, and satisfies `n < (d + 1) * 2 ^ d` and
  `2 ^ (d + 1) ≤ (d + 2) * n ^ 2`.
* `half_indep_small_deg_lt_two_pow`: in any half-connected graph, every
  independent set of vertices of degree `≤ d` (`d ≥ 1`) has size strictly
  less than `2 ^ d`.
* `balanced_completeMultipartite_order_le_22` and `turanGraph_order_le_22`:
  every balanced complete multipartite graph (every part `≤ n / 2`) and every
  Turán graph `T(n, k)` (`k ≥ 2`) that is half-connected satisfies `n ≤ 22`.
* `completeMultipartite_max_part_sandwich`: every half-connected complete
  multipartite graph with largest part of size `M` and `r = n - M` satisfies
  `M < 2 ^ r` and `2 ^ (r + 1) ≤ (r + 2) * n ^ 2`.
* `c4_joinInd_count`, `complete_tripartite_two_two_v2`, and
  `complete_tripartite_two_two_not_half`: exact formula
  `C(K_{a, 2, 2}) = 16 * 15^a - 16 * 8^a - 9 * 6^a + 20 * 5^a - 6 * 4^a`,
  `C(K_{a, 2, 2}) % 8 = 4` for `a ≥ 3`, and `¬ IsHalfConnected K_{a, 2, 2}`
  for every `a ≥ 1`.
* `connCount_eq_dpConnCount`: kernel-verified computable subset-DP evaluator
  matching `connectingCount G` on every finite graph `G : SimpleGraph (Fin n)`.
* `half_order_two_iff`, `half_order_three_iff`, `no_half_order_four`,
  `no_half_order_five`, `no_half_order_six`: complete classification of
  half-connected graphs of order `n ≤ 6` (`K_2` and `K_3` are the unique
  examples). -/
namespace OMA.S_half_connected_spanning_subgraphs.EdgeTransitiveSmall
open SimpleGraph Finset Degenerate Structure Monotonicity BipartiteApex
  EdgeConnectivity VertexTransitiveDirac Colors Stars Joins
open scoped Classical

/-! ### Part 1: Edge-transitive dichotomy & double-logarithmic sandwich -/

/-- A finite simple graph is edge-transitive if its automorphism group acts
transitively on unordered edges. -/
def IsEdgeTransitive {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ u₁ v₁ u₂ v₂ : Fin n, G.Adj u₁ v₁ → G.Adj u₂ v₂ →
    ∃ φ : G ≃g G, (φ u₁ = u₂ ∧ φ v₁ = v₂) ∨ (φ u₁ = v₂ ∧ φ v₁ = u₂)

private lemma exists_neighbor_of_connected {n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 2 ≤ n) (hconn : G.Connected) (u : Fin n) :
    ∃ v : Fin n, G.Adj u v := by
  have ⟨w, hw⟩ : ∃ w : Fin n, w ≠ u := by
    by_cases h0 : u = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
  obtain ⟨p⟩ := hconn u w
  cases p with
  | nil => exact (hw rfl).elim
  | cons hadj _ => exact ⟨_, hadj⟩

/-- Every connected edge-transitive graph of order `n ≥ 2` is either
vertex-transitive or bipartite. -/
theorem connected_edgeTransitive_vt_or_bipartite {n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 2 ≤ n) (hconn : G.Connected) (het : IsEdgeTransitive G) :
    IsVertexTransitive G ∨ IsBipartite G := by
  let u₀ : Fin n := ⟨0, by omega⟩
  obtain ⟨v₀, hv₀⟩ := exists_neighbor_of_connected hn hconn u₀
  let O₁ : Set (Fin n) := {x | ∃ φ : G ≃g G, φ u₀ = x}
  let O₂ : Set (Fin n) := {x | ∃ φ : G ≃g G, φ v₀ = x}
  have hcover : ∀ x : Fin n, x ∈ O₁ ∨ x ∈ O₂ := by
    intro x
    obtain ⟨y, hxy⟩ := exists_neighbor_of_connected hn hconn x
    obtain ⟨φ, ⟨h1, _⟩ | ⟨_, h2⟩⟩ := het u₀ v₀ x y hv₀ hxy
    · exact Or.inl ⟨φ, h1⟩
    · exact Or.inr ⟨φ, h2⟩
  by_cases hinter : ∃ z : Fin n, z ∈ O₁ ∧ z ∈ O₂
  · left
    obtain ⟨z, ⟨φ₁, hφ₁⟩, ⟨φ₂, hφ₂⟩⟩ := hinter
    let ψ : G ≃g G := φ₁.trans φ₂.symm
    have hψ : ψ u₀ = v₀ := by
      change φ₂.symm (φ₁ u₀) = v₀
      rw [hφ₁, ← hφ₂, RelIso.symm_apply_apply]
    have hall : ∀ x : Fin n, x ∈ O₁ := by
      intro x
      rcases hcover x with hx | ⟨τ, hτ⟩
      · exact hx
      · refine ⟨ψ.trans τ, ?_⟩
        change τ (ψ u₀) = x
        rw [hψ, hτ]
    intro x y
    obtain ⟨φx, hφx⟩ := hall x
    obtain ⟨φy, hφy⟩ := hall y
    refine ⟨φx.symm.trans φy, ?_⟩
    change φy (φx.symm x) = y
    rw [← hφx, RelIso.symm_apply_apply, hφy]
  · right
    refine ⟨fun x => decide (x ∈ O₁), ?_⟩
    intro x y hxy
    obtain ⟨φ, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := het u₀ v₀ x y hv₀ hxy
    · have hx : x ∈ O₁ := ⟨φ, h1⟩
      have hy : y ∉ O₁ := fun hy1 => hinter ⟨y, hy1, ⟨φ, h2⟩⟩
      simp [hx, hy]
    · have hy : y ∈ O₁ := ⟨φ, h1⟩
      have hx : x ∉ O₁ := fun hx1 => hinter ⟨x, hx1, ⟨φ, h2⟩⟩
      simp [hx, hy]

private lemma half_connected_is_connected {n : ℕ} {G : SimpleGraph (Fin n)}
    (hhalf : IsHalfConnected G) : G.Connected := by
  have hpos : 0 < connectingCount G := by
    have h2 := Nat.two_pow_pos G.edgeSet.ncard
    unfold IsHalfConnected at hhalf; omega
  obtain ⟨H, hHG, hHconn⟩ := Set.nonempty_of_ncard_ne_zero (by omega : connectingCount G ≠ 0)
  exact hHconn.mono hHG

/-- Every edge-transitive half-connected graph of order `n ≥ 3` is vertex-transitive. -/
theorem half_edgeTransitive_isVertexTransitive {n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 3 ≤ n) (het : IsEdgeTransitive G) (hhalf : IsHalfConnected G) :
    IsVertexTransitive G := by
  have hconn : G.Connected := half_connected_is_connected hhalf
  rcases connected_edgeTransitive_vt_or_bipartite (by omega) hconn het with hvt | hbip
  · exact hvt
  · exact (bipartite_not_half hn hbip hhalf).elim

/-- Every edge-transitive half-connected graph of order `n ≥ 3` is regular of some
degree `d` satisfying both `n < (d + 1) * 2 ^ d` and `2 ^ (d + 1) ≤ (d + 2) * n ^ 2`. -/
theorem half_edgeTransitive_deg_sandwich {n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 3 ≤ n) (het : IsEdgeTransitive G) (hhalf : IsHalfConnected G) :
    ∃ d : ℕ, (∀ v : Fin n, G.degree v = d) ∧
      n < (d + 1) * 2 ^ d ∧ 2 ^ (d + 1) ≤ (d + 2) * n ^ 2 := by
  have hvt := half_edgeTransitive_isVertexTransitive hn het hhalf
  let v₀ : Fin n := ⟨0, by omega⟩
  have hreg : ∀ v : Fin n, G.degree v = G.degree v₀ := fun v => vertexTransitive_regular hvt v v₀
  have hsand := half_vertexTransitive_deg_sandwich hvt hhalf v₀
  exact ⟨G.degree v₀, hreg, hsand.1, hsand.2⟩

/-! ### Part 2: Independent-set degree bound, complete multipartite / Turán, and `K_{a, 2, 2}` -/

private lemma bernoulli_nat_add (a k : ℕ) :
    a ^ k + k * a ^ (k - 1) ≤ (a + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have ih' : a ^ (m + 1) + (m + 1) * a ^ m ≤ (a + 1) ^ (m + 1) := by
        simpa using ih
      have hmul : (a + 1) * (a ^ (m + 1) + (m + 1) * a ^ m) ≤ (a + 1) * (a + 1) ^ (m + 1) :=
        Nat.mul_le_mul_left (a + 1) ih'
      rw [← pow_succ'] at hmul
      have hexp :
          a ^ (m + 2) + (m + 2) * a ^ (m + 1) ≤
            (a + 1) * (a ^ (m + 1) + (m + 1) * a ^ m) := by
        have h1 : (a + 1) * (a ^ (m + 1) + (m + 1) * a ^ m) =
            a ^ (m + 2) + (m + 2) * a ^ (m + 1) + (m + 1) * a ^ m := by
          ring
        omega
      simpa using hexp.trans hmul

private lemma two_mul_pred_pow_lt {x : ℕ} (hx : 2 ≤ x) :
    2 * (x - 1) ^ x < x ^ x := by
  have h1 := bernoulli_nat_add (x - 1) x
  have hadd : x - 1 + 1 = x := by omega
  rw [hadd] at h1
  have hpos : 0 < (x - 1) ^ (x - 1) := Nat.pow_pos (by omega)
  have hpow : (x - 1) ^ x = (x - 1) * (x - 1) ^ (x - 1) := by
    nth_rw 2 [← hadd]
    rw [pow_succ']
  have hlt : 2 * (x - 1) ^ x < (x - 1) ^ x + x * (x - 1) ^ (x - 1) := by
    rw [hpow]
    have hcoeff : 2 * (x - 1) < (x - 1) + x := by omega
    have := Nat.mul_lt_mul_of_pos_right hcoeff hpos
    linarith
  exact lt_of_lt_of_le hlt h1

/-- In any half-connected graph, every independent set `I` of vertices of degree `≤ d`
(`d ≥ 1`) satisfies `|I| < 2 ^ d`. -/
theorem half_indep_small_deg_lt_two_pow {n d : ℕ} {G : SimpleGraph (Fin n)}
    (hd : 1 ≤ d) (hhalf : IsHalfConnected G) (I : Finset (Fin n))
    (hind : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)
    (hdeg : ∀ v ∈ I, G.degree v ≤ d) :
    I.card < 2 ^ d := by
  have hle := half_indep_small_deg_card_le hhalf I hind hdeg
  by_contra hge
  push Not at hge
  have hx : 2 ≤ 2 ^ d := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
  have hbase := two_mul_pred_pow_lt hx
  have hpos_r : 0 < (2 ^ d - 1) ^ (I.card - 2 ^ d) := Nat.pow_pos (by omega)
  have hpow1 : (2 ^ d - 1) ^ I.card = (2 ^ d - 1) ^ (2 ^ d) * (2 ^ d - 1) ^ (I.card - 2 ^ d) := by
    rw [← pow_add, Nat.add_sub_cancel' hge]
  have hpow2 : (2 ^ d) ^ I.card = (2 ^ d) ^ (2 ^ d) * (2 ^ d) ^ (I.card - 2 ^ d) := by
    rw [← pow_add, Nat.add_sub_cancel' hge]
  have hstrict : 2 * (2 ^ d - 1) ^ I.card < (2 ^ d) ^ I.card := by
    rw [hpow1, hpow2]
    calc
      2 * ((2 ^ d - 1) ^ (2 ^ d) * (2 ^ d - 1) ^ (I.card - 2 ^ d))
          = (2 * (2 ^ d - 1) ^ (2 ^ d)) * (2 ^ d - 1) ^ (I.card - 2 ^ d) := by ring
      _ < (2 ^ d) ^ (2 ^ d) * (2 ^ d - 1) ^ (I.card - 2 ^ d) :=
          Nat.mul_lt_mul_of_pos_right hbase hpos_r
      _ ≤ (2 ^ d) ^ (2 ^ d) * (2 ^ d) ^ (I.card - 2 ^ d) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  omega

/-- The complete multipartite graph determined by a partition `part : Fin n → Fin k`:
two vertices are adjacent iff they lie in distinct parts. -/
def completeMultipartite {n k : ℕ} (part : Fin n → Fin k) : SimpleGraph (Fin n) where
  Adj u v := part u ≠ part v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

/-- The Turán graph `T(n, k)` on `Fin n` with `k` balanced parts (`i ↦ i % k`). -/
def turanGraph (n k : ℕ) (hk : 0 < k) : SimpleGraph (Fin n) :=
  completeMultipartite (fun i : Fin n => ⟨i.1 % k, Nat.mod_lt i.1 hk⟩)

theorem completeMultipartite_degree {n k : ℕ} (part : Fin n → Fin k) (v : Fin n) :
    (completeMultipartite part).degree v + (univ.filter (fun u => part u = part v)).card = n := by
  rw [← card_neighborFinset_eq_degree]
  have hnb : (completeMultipartite part).neighborFinset v =
      univ.filter (fun u => part u ≠ part v) := by
    ext u
    rw [mem_neighborFinset, mem_filter]
    simp [completeMultipartite, ne_comm]
  rw [hnb]
  have hdisj : Disjoint (univ.filter (fun u => part u ≠ part v))
      (univ.filter (fun u => part u = part v)) :=
    Finset.disjoint_filter.mpr (fun _ _ hne heq => hne heq)
  have hunion : univ.filter (fun u => part u ≠ part v) ∪ univ.filter (fun u => part u = part v) = univ := by
    ext u; simp [em']
  rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]

/-- Every balanced complete multipartite graph (every part of size `≤ n / 2`)
that is half-connected has order `n ≤ 22`. -/
theorem balanced_completeMultipartite_order_le_22 {n k : ℕ} {part : Fin n → Fin k}
    (hbal : ∀ c : Fin k, 2 * (univ.filter (fun u => part u = c)).card ≤ n)
    (hhalf : IsHalfConnected (completeMultipartite part)) :
    n ≤ 22 := by
  refine half_dirac_order_le_22 (fun v => ?_) hhalf
  have hdeg := completeMultipartite_degree part v
  have hb := hbal (part v)
  omega

/-- Every half-connected Turán graph `T(n, k)` (`k ≥ 2`) has order `n ≤ 22`. -/
theorem turanGraph_order_le_22 {n k : ℕ} (hk : 2 ≤ k)
    (hhalf : IsHalfConnected (turanGraph n k (by omega))) :
    n ≤ 22 := by
  by_cases hn22 : n ≤ 22
  · exact hn22
  · by_cases hk2 : k = 2
    · subst hk2
      have hbip : IsBipartite (turanGraph n 2 (by omega)) := by
        refine ⟨fun i => decide (i.1 % 2 = 0), ?_⟩
        intro u v huv
        change (⟨u.1 % 2, _⟩ : Fin 2) ≠ ⟨v.1 % 2, _⟩ at huv
        have hne : u.1 % 2 ≠ v.1 % 2 := fun h => huv (Fin.ext h)
        by_cases hu : u.1 % 2 = 0 <;> by_cases hv : v.1 % 2 = 0 <;> simp [hu, hv] at hne ⊢
        omega
      have := (half_connected_bipartite_order_eq_two hbip hhalf).1
      omega
    · have hk3 : 3 ≤ k := by omega
      refine balanced_completeMultipartite_order_le_22 (fun c => ?_) hhalf
      have hle : (univ.filter (fun i : Fin n =>
          (⟨i.1 % k, Nat.mod_lt i.1 (by omega)⟩ : Fin k) = c)).card ≤ n / k + 1 := by
        let S := univ.filter (fun i : Fin n =>
          (⟨i.1 % k, Nat.mod_lt i.1 (by omega)⟩ : Fin k) = c)
        have hinj : Set.InjOn (fun i : Fin n => (⟨i.1 / k, Nat.lt_succ_of_le
            (Nat.div_le_div_right (Nat.le_of_lt i.2))⟩ : Fin (n / k + 1))) (S : Set (Fin n)) := by
          intro i hi j hj heq
          have hi' : i.1 % k = c.1 := congrArg Fin.val (mem_filter.mp hi).2
          have hj' : j.1 % k = c.1 := congrArg Fin.val (mem_filter.mp hj).2
          have hdiv : i.1 / k = j.1 / k := by
            simpa using congrArg Fin.val heq
          apply Fin.ext
          have h1 := Nat.div_add_mod i.1 k
          have h2 := Nat.div_add_mod j.1 k
          rw [hdiv, hi'] at h1
          rw [hj'] at h2
          omega
        calc
          S.card = (S.image (fun i : Fin n => (⟨i.1 / k, Nat.lt_succ_of_le
              (Nat.div_le_div_right (Nat.le_of_lt i.2))⟩ : Fin (n / k + 1)))).card :=
            (Finset.card_image_of_injOn hinj).symm
          _ ≤ (univ : Finset (Fin (n / k + 1))).card := card_le_card (subset_univ _)
          _ = n / k + 1 := by simp
      have hdiv3 : n / k ≤ n / 3 := Nat.div_le_div_left hk3 (by omega)
      omega

private lemma pow_div_linear_mono {a b : ℕ} (hab : a ≤ b) :
    (b + 2) * 2 ^ (a + 1) ≤ (a + 2) * 2 ^ (b + 1) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; simp
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h; exact le_rfl
    · have ih' := ih (by omega)
      have h2 : (b + 1 + 2) * 2 ^ (a + 1) ≤ 2 * ((b + 2) * 2 ^ (a + 1)) := by
        have : b + 3 ≤ 2 * (b + 2) := by omega
        calc
          (b + 1 + 2) * 2 ^ (a + 1) ≤ (2 * (b + 2)) * 2 ^ (a + 1) :=
            Nat.mul_le_mul_right _ this
          _ = 2 * ((b + 2) * 2 ^ (a + 1)) := by ring
      calc
        (b + 1 + 2) * 2 ^ (a + 1) ≤ 2 * ((b + 2) * 2 ^ (a + 1)) := h2
        _ ≤ 2 * ((a + 2) * 2 ^ (b + 1)) := Nat.mul_le_mul_left 2 ih'
        _ = (a + 2) * 2 ^ (b + 1 + 1) := by rw [pow_succ']; ring

/-- Every half-connected complete multipartite graph with a largest part of size `M`
and complementary size `r = n - M` satisfies `M < 2 ^ r` and
`2 ^ (r + 1) ≤ (r + 2) * n ^ 2`. -/
theorem completeMultipartite_max_part_sandwich {n k : ℕ} {part : Fin n → Fin k}
    (c₀ : Fin k) (hhalf : IsHalfConnected (completeMultipartite part))
    (hmax : ∀ c : Fin k,
      (univ.filter (fun u => part u = c)).card ≤ (univ.filter (fun u => part u = c₀)).card) :
    let M := (univ.filter (fun u => part u = c₀)).card
    let r := n - M
    M < 2 ^ r ∧ 2 ^ (r + 1) ≤ (r + 2) * n ^ 2 := by
  intro M r
  have hn2 : 2 ≤ n := half_connected_two_le_order hhalf
  have hconn : (completeMultipartite part).Connected := half_connected_is_connected hhalf
  let I := univ.filter (fun u => part u = c₀)
  have hM_pos : 1 ≤ M := by
    let v₀ : Fin n := ⟨0, by omega⟩
    have hv₀ : v₀ ∈ univ.filter (fun u => part u = part v₀) := by simp
    have h1 : 1 ≤ (univ.filter (fun u => part u = part v₀)).card := card_pos.mpr ⟨v₀, hv₀⟩
    exact h1.trans (hmax (part v₀))
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hMn : M = n := by
      have hle : M ≤ n := by
        simpa [Fintype.card_fin] using card_le_card (subset_univ I)
      omega
    have hIuniv : I = univ := Finset.eq_univ_of_card I (by simpa [Fintype.card_fin] using hMn)
    obtain ⟨v, hv⟩ := exists_neighbor_of_connected hn2 hconn ⟨0, by omega⟩
    have h0m : (⟨0, by omega⟩ : Fin n) ∈ I := hIuniv.symm ▸ mem_univ _
    have hvm : v ∈ I := hIuniv.symm ▸ mem_univ _
    have h0 : part ⟨0, by omega⟩ = c₀ := (mem_filter.mp h0m).2
    have h1 : part v = c₀ := (mem_filter.mp hvm).2
    exact hv (h0.trans h1.symm)
  have hM_lt : M < 2 ^ r := by
    refine half_indep_small_deg_lt_two_pow hr_pos hhalf I ?_ ?_
    · intro u hu v hv hadj
      exact hadj ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
    · intro v hv
      have hdeg := completeMultipartite_degree part v
      rw [(mem_filter.mp hv).2] at hdeg
      omega
  have hdiam : ∀ u v : Fin n, u ≠ v →
      (completeMultipartite part).Adj u v ∨
        ∃ w : Fin n, (completeMultipartite part).Adj u w ∧ (completeMultipartite part).Adj w v := by
    intro u v _
    by_cases hna : (completeMultipartite part).Adj u v
    · exact Or.inl hna
    · right
      have heq : part u = part v := Classical.not_not.mp hna
      obtain ⟨w, hw⟩ := exists_neighbor_of_connected hn2 hconn u
      exact ⟨w, hw, by change part w ≠ part v; rw [← heq]; exact hw.symm⟩
  obtain ⟨v, hv⟩ := half_diam_two_min_deg_bound hdiam hhalf
  have hr_le : r ≤ (completeMultipartite part).degree v := by
    have hdeg := completeMultipartite_degree part v
    have hm := hmax (part v)
    omega
  have hmono := pow_div_linear_mono hr_le
  have hupper : 2 ^ (r + 1) ≤ (r + 2) * n ^ 2 := by
    have hmul : ((completeMultipartite part).degree v + 2) * 2 ^ (r + 1) ≤
        ((completeMultipartite part).degree v + 2) * ((r + 2) * n ^ 2) := by
      calc
        ((completeMultipartite part).degree v + 2) * 2 ^ (r + 1)
            ≤ (r + 2) * 2 ^ ((completeMultipartite part).degree v + 1) := hmono
        _ ≤ (r + 2) * (((completeMultipartite part).degree v + 2) * n ^ 2) :=
            Nat.mul_le_mul_left _ hv
        _ = ((completeMultipartite part).degree v + 2) * ((r + 2) * n ^ 2) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  exact ⟨hM_lt, hupper⟩

/-! #### Exact formula and 2-adic exclusion for `K_{a, 2, 2} = C_4 ∨ I_a` -/

/-- The 4-cycle `C_4 = K_{2, 2}` on `Fin 4`: `{0, 2}` completely joined to `{1, 3}`. -/
def c4Graph : SimpleGraph (Fin 4) where
  Adj u v := (u.1 + v.1) % 2 = 1
  symm := ⟨fun u v h => by rw [Nat.add_comm]; exact h⟩
  loopless := ⟨fun u h => by omega⟩

private lemma c4Graph_edge_card : c4Graph.edgeSet.ncard = 4 := by
  have hset : c4Graph.edgeSet = {s(0, 1), s(0, 3), s(1, 2), s(2, 3)} := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      fin_cases u <;> fin_cases v <;> simp [c4Graph]
  rw [hset]
  have h1 : s((0 : Fin 4), (1 : Fin 4)) ∉ ({s(0, 3), s(1, 2), s(2, 3)} : Set (Sym2 (Fin 4))) := by
    simp
  have h2 : s((0 : Fin 4), (3 : Fin 4)) ∉ ({s(1, 2), s(2, 3)} : Set (Sym2 (Fin 4))) := by
    simp
  have h3 : s((1 : Fin 4), (2 : Fin 4)) ∉ ({s(2, 3)} : Set (Sym2 (Fin 4))) := by
    simp
  rw [Set.ncard_insert_of_notMem h1, Set.ncard_insert_of_notMem h2,
      Set.ncard_insert_of_notMem h3, Set.ncard_singleton]

private def rg4 : Fin 15 → Fin 4 → Fin 4
  | 0  => ![0, 0, 0, 0]
  | 1  => ![0, 0, 0, 1]
  | 2  => ![0, 0, 1, 0]
  | 3  => ![0, 1, 0, 0]
  | 4  => ![0, 1, 1, 1]
  | 5  => ![0, 0, 1, 1]
  | 6  => ![0, 1, 0, 1]
  | 7  => ![0, 1, 1, 0]
  | 8  => ![0, 0, 1, 2]
  | 9  => ![0, 1, 0, 2]
  | 10 => ![0, 1, 2, 0]
  | 11 => ![0, 1, 1, 2]
  | 12 => ![0, 1, 2, 1]
  | 13 => ![0, 1, 2, 2]
  | 14 => ![0, 1, 2, 3]

private abbrev canonPart4 (i : Fin 15) : Partition 4 := Setoid.ker (rg4 i)

private lemma canonPart4_injective : Function.Injective canonPart4 := by
  have hdec : ∀ i j : Fin 15,
      (∀ u v : Fin 4, decide (rg4 i u = rg4 i v) = decide (rg4 j u = rg4 j v)) → i = j := by
    decide
  intro i j h
  refine hdec i j fun u v => ?_
  have hr : (canonPart4 i).r u v ↔ (canonPart4 j).r u v := by rw [h]
  change decide (rg4 i u = rg4 i v) = decide (rg4 j u = rg4 j v)
  simp only [decide_eq_decide]
  exact hr

private lemma setoid_eq_ker4 (p : Partition 4) (f : Fin 4 → Fin 4)
    (h01 : p.r 0 1 ↔ f 0 = f 1) (h02 : p.r 0 2 ↔ f 0 = f 2) (h03 : p.r 0 3 ↔ f 0 = f 3)
    (h12 : p.r 1 2 ↔ f 1 = f 2) (h13 : p.r 1 3 ↔ f 1 = f 3) (h23 : p.r 2 3 ↔ f 2 = f 3) :
    Setoid.ker f = p := by
  apply Setoid.ext
  intro u v
  change (f u = f v) ↔ p.r u v
  fin_cases u <;> fin_cases v
  · simp
  · exact h01.symm
  · exact h02.symm
  · exact h03.symm
  · exact ⟨fun h => p.symm (h01.mpr h.symm), fun h => (h01.mp (p.symm h)).symm⟩
  · simp
  · exact h12.symm
  · exact h13.symm
  · exact ⟨fun h => p.symm (h02.mpr h.symm), fun h => (h02.mp (p.symm h)).symm⟩
  · exact ⟨fun h => p.symm (h12.mpr h.symm), fun h => (h12.mp (p.symm h)).symm⟩
  · simp
  · exact h23.symm
  · exact ⟨fun h => p.symm (h03.mpr h.symm), fun h => (h03.mp (p.symm h)).symm⟩
  · exact ⟨fun h => p.symm (h13.mpr h.symm), fun h => (h13.mp (p.symm h)).symm⟩
  · exact ⟨fun h => p.symm (h23.mpr h.symm), fun h => (h23.mp (p.symm h)).symm⟩
  · simp

private lemma canonPart4_surjective : Function.Surjective canonPart4 := by
  intro p
  by_cases h01 : p.r 0 1 <;> by_cases h02 : p.r 0 2 <;> by_cases h03 : p.r 0 3
  · exact ⟨0, setoid_eq_ker4 p (rg4 0) (by simp [rg4, h01]) (by simp [rg4, h02])
      (by simp [rg4, h03]) (by simp [rg4, p.trans (p.symm h01) h02])
      (by simp [rg4, p.trans (p.symm h01) h03]) (by simp [rg4, p.trans (p.symm h02) h03])⟩
  · exact ⟨1, setoid_eq_ker4 p (rg4 1) (by simp [rg4, h01]) (by simp [rg4, h02])
      (by simp [rg4, h03]) (by simp [rg4, p.trans (p.symm h01) h02])
      (by simp [rg4]; intro h; exact h03 (p.trans h01 h))
      (by simp [rg4]; intro h; exact h03 (p.trans h02 h))⟩
  · exact ⟨2, setoid_eq_ker4 p (rg4 2) (by simp [rg4, h01]) (by simp [rg4, h02])
      (by simp [rg4, h03])
      (by simp [rg4]; intro h; exact h02 (p.trans h01 h))
      (by simp [rg4, p.trans (p.symm h01) h03])
      (by simp [rg4]; intro h; exact h02 (p.trans h03 (p.symm h)))⟩
  · by_cases h23 : p.r 2 3
    · exact ⟨5, setoid_eq_ker4 p (rg4 5) (by simp [rg4, h01]) (by simp [rg4, h02])
        (by simp [rg4, h03])
        (by simp [rg4]; intro h; exact h02 (p.trans h01 h))
        (by simp [rg4]; intro h; exact h03 (p.trans h01 h))
        (by simp [rg4, h23])⟩
    · exact ⟨8, setoid_eq_ker4 p (rg4 8) (by simp [rg4, h01]) (by simp [rg4, h02])
        (by simp [rg4, h03])
        (by simp [rg4]; intro h; exact h02 (p.trans h01 h))
        (by simp [rg4]; intro h; exact h03 (p.trans h01 h))
        (by simp [rg4, h23])⟩
  · exact ⟨3, setoid_eq_ker4 p (rg4 3) (by simp [rg4, h01]) (by simp [rg4, h02])
      (by simp [rg4, h03])
      (by simp [rg4]; intro h; exact h01 (p.trans h02 (p.symm h)))
      (by simp [rg4]; intro h; exact h01 (p.trans h03 (p.symm h)))
      (by simp [rg4, p.trans (p.symm h02) h03])⟩
  · by_cases h13 : p.r 1 3
    · exact ⟨6, setoid_eq_ker4 p (rg4 6) (by simp [rg4, h01]) (by simp [rg4, h02])
        (by simp [rg4, h03])
        (by simp [rg4]; intro h; exact h01 (p.trans h02 (p.symm h)))
        (by simp [rg4, h13])
        (by simp [rg4]; intro h; exact h03 (p.trans h02 h))⟩
    · exact ⟨9, setoid_eq_ker4 p (rg4 9) (by simp [rg4, h01]) (by simp [rg4, h02])
        (by simp [rg4, h03])
        (by simp [rg4]; intro h; exact h01 (p.trans h02 (p.symm h)))
        (by simp [rg4, h13])
        (by simp [rg4]; intro h; exact h03 (p.trans h02 h))⟩
  · by_cases h12 : p.r 1 2
    · exact ⟨7, setoid_eq_ker4 p (rg4 7) (by simp [rg4, h01]) (by simp [rg4, h02])
        (by simp [rg4, h03]) (by simp [rg4, h12])
        (by simp [rg4]; intro h; exact h01 (p.trans h03 (p.symm h)))
        (by simp [rg4]; intro h; exact h02 (p.trans h03 (p.symm h)))⟩
    · exact ⟨10, setoid_eq_ker4 p (rg4 10) (by simp [rg4, h01]) (by simp [rg4, h02])
        (by simp [rg4, h03]) (by simp [rg4, h12])
        (by simp [rg4]; intro h; exact h01 (p.trans h03 (p.symm h)))
        (by simp [rg4]; intro h; exact h02 (p.trans h03 (p.symm h)))⟩
  · by_cases h12 : p.r 1 2 <;> by_cases h13 : p.r 1 3
    · exact ⟨4, setoid_eq_ker4 p (rg4 4) (by simp [rg4, h01]) (by simp [rg4, h02])
        (by simp [rg4, h03]) (by simp [rg4, h12]) (by simp [rg4, h13])
        (by simp [rg4, p.trans (p.symm h12) h13])⟩
    · exact ⟨11, setoid_eq_ker4 p (rg4 11) (by simp [rg4, h01]) (by simp [rg4, h02])
        (by simp [rg4, h03]) (by simp [rg4, h12]) (by simp [rg4, h13])
        (by simp [rg4]; intro h; exact h13 (p.trans h12 h))⟩
    · exact ⟨12, setoid_eq_ker4 p (rg4 12) (by simp [rg4, h01]) (by simp [rg4, h02])
        (by simp [rg4, h03]) (by simp [rg4, h12]) (by simp [rg4, h13])
        (by simp [rg4]; intro h; exact h12 (p.trans h13 (p.symm h)))⟩
    · by_cases h23 : p.r 2 3
      · exact ⟨13, setoid_eq_ker4 p (rg4 13) (by simp [rg4, h01]) (by simp [rg4, h02])
          (by simp [rg4, h03]) (by simp [rg4, h12]) (by simp [rg4, h13])
          (by simp [rg4, h23])⟩
      · exact ⟨14, setoid_eq_ker4 p (rg4 14) (by simp [rg4, h01]) (by simp [rg4, h02])
          (by simp [rg4, h03]) (by simp [rg4, h12]) (by simp [rg4, h13])
          (by simp [rg4, h23])⟩

private lemma blocks_ker_eq {n : ℕ} (f : Fin n → Fin n) :
    blocks (Setoid.ker f) = (univ.image f).card := by
  unfold blocks
  rw [Nat.card_eq_fintype_card]
  have e : Quotient (Setoid.ker f) ≃ (univ.image f) :=
    { toFun := Quotient.lift (fun x => ⟨f x, mem_image_of_mem f (mem_univ x)⟩)
        (fun _ _ h => Subtype.ext h)
      invFun := fun y => Quotient.mk (Setoid.ker f) (Classical.choose (mem_image.mp y.2))
      left_inv := fun q => by
        refine Quotient.inductionOn q fun x => ?_
        apply Quotient.sound
        change f (Classical.choose (mem_image.mp (mem_image_of_mem f (mem_univ x)))) = f x
        exact (Classical.choose_spec (mem_image.mp (mem_image_of_mem f (mem_univ x)))).2
      right_inv := fun y => by
        apply Subtype.ext
        exact (Classical.choose_spec (mem_image.mp y.2)).2 }
  rw [Fintype.card_congr e, Fintype.card_coe]

private lemma edgeSet_ncard_eq_ordered_pairs {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.edgeSet.ncard =
      ((univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)).card := by
  rw [← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    have hp' := mem_filter.mp hp
    exact (mem_edgeSet G).mpr hp'.2.2
  · intro p q hp hq heq
    have hp' := (mem_filter.mp hp).2.1
    have hq' := (mem_filter.mp hq).2.1
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · rw [h1, h2] at hp'; exact (lt_asymm hp' hq').elim
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := (mem_edgeSet G).mp he
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · exact ⟨(u, v), mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hlt, huv⟩), rfl⟩
      · exact (huv.ne rfl).elim
      · exact ⟨(v, u), mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hgt, huv.symm⟩), Sym2.eq_swap⟩

private lemma internal_c4_ker (f : Fin 4 → Fin 4) :
    internal c4Graph (Setoid.ker f) =
      ((univ : Finset (Fin 4 × Fin 4)).filter
        (fun p => p.1 < p.2 ∧ (p.1.1 + p.2.1) % 2 = 1 ∧ f p.1 = f p.2)).card := by
  unfold internal
  rw [edgeSet_ncard_eq_ordered_pairs]
  congr 1; ext p
  simp [samePart, c4Graph, Setoid.ker_def]

private lemma weight_ker_univ {n : ℕ} (f : Fin n → Fin n) :
    weight (Setoid.ker f) (univ : Finset (Fin n)) =
      ∑ x : Fin n, 2 ^ ((univ.filter (fun y : Fin n => y < x ∧ f y = f x)).card) := by
  unfold weight
  congr 1; funext x; congr 2; ext y
  simp [Setoid.ker_def]

private lemma term_c4_canon (i : Fin 15) (a : ℕ) :
    Stars.term c4Graph (fun _ : Fin a => (univ : Finset (Fin 4))) (canonPart4 i) =
      (-1 : ℤ) ^ ((univ.image (rg4 i)).card - 1) *
        (((univ.image (rg4 i)).card - 1).factorial : ℤ) *
        2 ^ ((univ : Finset (Fin 4 × Fin 4)).filter
          (fun p => p.1 < p.2 ∧ (p.1.1 + p.2.1) % 2 = 1 ∧ rg4 i p.1 = rg4 i p.2)).card *
        ((∑ x : Fin 4, 2 ^ ((univ.filter (fun y : Fin 4 => y < x ∧ rg4 i y = rg4 i x)).card) : ℕ) : ℤ) ^ a := by
  unfold Stars.term
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [blocks_ker_eq, internal_c4_ker, weight_ker_univ]

private lemma sum_fin15 (f : Fin 15 → ℤ) :
    ∑ i : Fin 15, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 +
      f 10 + f 11 + f 12 + f 13 + f 14 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 +
    (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + f 14))))))))))))) = _
  ring

/-- Exact closed-form count of connected spanning subgraphs of `K_{a, 2, 2} = C_4 ∨ I_a`. -/
theorem c4_joinInd_count (a : ℕ) :
    (connectingCount (joinInd c4Graph a) : ℤ) =
      16 * 15 ^ a - 16 * 8 ^ a - 9 * 6 ^ a + 20 * 5 ^ a - 6 * 4 ^ a := by
  rw [joinInd, Stars.formula (0 : Fin 4)]
  let e : Fin 15 ≃ Partition 4 :=
    Equiv.ofBijective canonPart4 ⟨canonPart4_injective, canonPart4_surjective⟩
  rw [← Equiv.sum_comp e]
  have he : ∀ i : Fin 15, e i = canonPart4 i := fun _ => rfl
  simp_rw [he]
  rw [sum_fin15]
  simp_rw [term_c4_canon]
  have h0 : (univ.image (rg4 0)).card = 1 ∧
      ((univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 < p.2 ∧ (p.1.1 + p.2.1) % 2 = 1 ∧ rg4 0 p.1 = rg4 0 p.2)).card = 4 ∧
      (∑ x : Fin 4, 2 ^ ((univ.filter (fun y : Fin 4 => y < x ∧ rg4 0 y = rg4 0 x)).card)) = 15 := by decide
  have h1 : (univ.image (rg4 1)).card = 2 ∧
      ((univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 < p.2 ∧ (p.1.1 + p.2.1) % 2 = 1 ∧ rg4 1 p.1 = rg4 1 p.2)).card = 2 ∧
      (∑ x : Fin 4, 2 ^ ((univ.filter (fun y : Fin 4 => y < x ∧ rg4 1 y = rg4 1 x)).card)) = 8 := by decide
  have h2 : (univ.image (rg4 2)).card = 2 ∧
      ((univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 < p.2 ∧ (p.1.1 + p.2.1) % 2 = 1 ∧ rg4 2 p.1 = rg4 2 p.2)).card = 2 ∧
      (∑ x : Fin 4, 2 ^ ((univ.filter (fun y : Fin 4 => y < x ∧ rg4 2 y = rg4 2 x)).card)) = 8 := by decide
  have h3 : (univ.image (rg4 3)).card = 2 ∧
      ((univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 < p.2 ∧ (p.1.1 + p.2.1) % 2 = 1 ∧ rg4 3 p.1 = rg4 3 p.2)).card = 2 ∧
      (∑ x : Fin 4, 2 ^ ((univ.filter (fun y : Fin 4 => y < x ∧ rg4 3 y = rg4 3 x)).card)) = 8 := by decide
  have h4 : (univ.image (rg4 4)).card = 2 ∧
      ((univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 < p.2 ∧ (p.1.1 + p.2.1) % 2 = 1 ∧ rg4 4 p.1 = rg4 4 p.2)).card = 2 ∧
      (∑ x : Fin 4, 2 ^ ((univ.filter (fun y : Fin 4 => y < x ∧ rg4 4 y = rg4 4 x)).card)) = 8 := by decide
  have h5 : (univ.image (rg4 5)).card = 2 ∧
      ((univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 < p.2 ∧ (p.1.1 + p.2.1) % 2 = 1 ∧ rg4 5 p.1 = rg4 5 p.2)).card = 2 ∧
      (∑ x : Fin 4, 2 ^ ((univ.filter (fun y : Fin 4 => y < x ∧ rg4 5 y = rg4 5 x)).card)) = 6 := by decide
  have h6 : (univ.image (rg4 6)).card = 2 ∧
      ((univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 < p.2 ∧ (p.1.1 + p.2.1) % 2 = 1 ∧ rg4 6 p.1 = rg4 6 p.2)).card = 0 ∧
      (∑ x : Fin 4, 2 ^ ((univ.filter (fun y : Fin 4 => y < x ∧ rg4 6 y = rg4 6 x)).card)) = 6 := by decide
  have h7 : (univ.image (rg4 7)).card = 2 ∧
      ((univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 < p.2 ∧ (p.1.1 + p.2.1) % 2 = 1 ∧ rg4 7 p.1 = rg4 7 p.2)).card = 2 ∧
      (∑ x : Fin 4, 2 ^ ((univ.filter (fun y : Fin 4 => y < x ∧ rg4 7 y = rg4 7 x)).card)) = 6 := by decide
  have h8 : (univ.image (rg4 8)).card = 3 ∧
      ((univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 < p.2 ∧ (p.1.1 + p.2.1) % 2 = 1 ∧ rg4 8 p.1 = rg4 8 p.2)).card = 1 ∧
      (∑ x : Fin 4, 2 ^ ((univ.filter (fun y : Fin 4 => y < x ∧ rg4 8 y = rg4 8 x)).card)) = 5 := by decide
  have h9 : (univ.image (rg4 9)).card = 3 ∧
      ((univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 < p.2 ∧ (p.1.1 + p.2.1) % 2 = 1 ∧ rg4 9 p.1 = rg4 9 p.2)).card = 0 ∧
      (∑ x : Fin 4, 2 ^ ((univ.filter (fun y : Fin 4 => y < x ∧ rg4 9 y = rg4 9 x)).card)) = 5 := by decide
  have h10 : (univ.image (rg4 10)).card = 3 ∧
      ((univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 < p.2 ∧ (p.1.1 + p.2.1) % 2 = 1 ∧ rg4 10 p.1 = rg4 10 p.2)).card = 1 ∧
      (∑ x : Fin 4, 2 ^ ((univ.filter (fun y : Fin 4 => y < x ∧ rg4 10 y = rg4 10 x)).card)) = 5 := by decide
  have h11 : (univ.image (rg4 11)).card = 3 ∧
      ((univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 < p.2 ∧ (p.1.1 + p.2.1) % 2 = 1 ∧ rg4 11 p.1 = rg4 11 p.2)).card = 1 ∧
      (∑ x : Fin 4, 2 ^ ((univ.filter (fun y : Fin 4 => y < x ∧ rg4 11 y = rg4 11 x)).card)) = 5 := by decide
  have h12 : (univ.image (rg4 12)).card = 3 ∧
      ((univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 < p.2 ∧ (p.1.1 + p.2.1) % 2 = 1 ∧ rg4 12 p.1 = rg4 12 p.2)).card = 0 ∧
      (∑ x : Fin 4, 2 ^ ((univ.filter (fun y : Fin 4 => y < x ∧ rg4 12 y = rg4 12 x)).card)) = 5 := by decide
  have h13 : (univ.image (rg4 13)).card = 3 ∧
      ((univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 < p.2 ∧ (p.1.1 + p.2.1) % 2 = 1 ∧ rg4 13 p.1 = rg4 13 p.2)).card = 1 ∧
      (∑ x : Fin 4, 2 ^ ((univ.filter (fun y : Fin 4 => y < x ∧ rg4 13 y = rg4 13 x)).card)) = 5 := by decide
  have h14 : (univ.image (rg4 14)).card = 4 ∧
      ((univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 < p.2 ∧ (p.1.1 + p.2.1) % 2 = 1 ∧ rg4 14 p.1 = rg4 14 p.2)).card = 0 ∧
      (∑ x : Fin 4, 2 ^ ((univ.filter (fun y : Fin 4 => y < x ∧ rg4 14 y = rg4 14 x)).card)) = 4 := by decide
  change _ = _
  rw [h0.1, h0.2.1, h0.2.2, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2,
      h3.1, h3.2.1, h3.2.2, h4.1, h4.2.1, h4.2.2, h5.1, h5.2.1, h5.2.2,
      h6.1, h6.2.1, h6.2.2, h7.1, h7.2.1, h7.2.2, h8.1, h8.2.1, h8.2.2,
      h9.1, h9.2.1, h9.2.2, h10.1, h10.2.1, h10.2.2, h11.1, h11.2.1, h11.2.2,
      h12.1, h12.2.1, h12.2.2, h13.1, h13.2.1, h13.2.2, h14.1, h14.2.1, h14.2.2]
  norm_num [Nat.factorial]
  ring

/-- For every `a ≥ 3`, `connectingCount (K_{a, 2, 2}) ≡ 4 [MOD 8]`, so `v_2(C) = 2`. -/
theorem complete_tripartite_two_two_v2 {a : ℕ} (ha : 3 ≤ a) :
    connectingCount (joinInd c4Graph a) % 8 = 4 := by
  have hz := c4_joinInd_count a
  have h8_dvd : (8 : ℤ) ∣ (8 : ℤ) ^ a := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
    rw [pow_add]; exact dvd_mul_of_dvd_left (by norm_num) _
  have h6_dvd : (8 : ℤ) ∣ (6 : ℤ) ^ a := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
    rw [pow_add]; exact dvd_mul_of_dvd_left (by norm_num) _
  have h4_dvd : (8 : ℤ) ∣ (4 : ℤ) ^ a := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
    rw [pow_add]; exact dvd_mul_of_dvd_left (by norm_num) _
  have h5_odd : Odd ((5 : ℤ) ^ a) := Odd.pow (by decide)
  obtain ⟨t, ht⟩ := h5_odd
  have h20 : (20 : ℤ) * (5 : ℤ) ^ a ≡ 4 [ZMOD 8] := by
    rw [ht, Int.modEq_iff_dvd]
    exact ⟨-(5 * t + 2), by ring⟩
  have hmod : (connectingCount (joinInd c4Graph a) : ℤ) ≡ 4 [ZMOD 8] := by
    rw [hz]
    have h1 : (16 : ℤ) * 15 ^ a ≡ 0 [ZMOD 8] := Int.modEq_zero_iff_dvd.mpr ⟨2 * 15 ^ a, by ring⟩
    have h2 : (16 : ℤ) * 8 ^ a ≡ 0 [ZMOD 8] := Int.modEq_zero_iff_dvd.mpr ⟨2 * 8 ^ a, by ring⟩
    have h3 : (9 : ℤ) * 6 ^ a ≡ 0 [ZMOD 8] := Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h6_dvd _)
    have h4 : (6 : ℤ) * 4 ^ a ≡ 0 [ZMOD 8] := Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h4_dvd _)
    have hc := (((h1.sub h2).sub h3).add h20).sub h4
    simpa using hc
  have hzm : (connectingCount (joinInd c4Graph a) : ℤ) % 8 = 4 := hmod
  omega

/-- Every complete tripartite graph `K_{a, 2, 2} = C_4 ∨ I_a` (`a ≥ 1`) is not half-connected. -/
theorem complete_tripartite_two_two_not_half (a : ℕ) (ha : 1 ≤ a) :
    ¬ IsHalfConnected (joinInd c4Graph a) := by
  intro hhalf
  have hedge : (joinInd c4Graph a).edgeSet.ncard = 4 + a * 4 := by
    rw [joinInd_edge_card, c4Graph_edge_card]
  rcases (show a = 1 ∨ a = 2 ∨ 3 ≤ a by omega) with rfl | rfl | ha3
  · have hc := c4_joinInd_count 1
    norm_num at hc
    have hcn : connectingCount (joinInd c4Graph 1) = 134 := by omega
    unfold IsHalfConnected at hhalf
    rw [hedge, hcn] at hhalf
    norm_num at hhalf
  · have hc := c4_joinInd_count 2
    norm_num at hc
    have hcn : connectingCount (joinInd c4Graph 2) = 2656 := by omega
    unfold IsHalfConnected at hhalf
    rw [hedge, hcn] at hhalf
    norm_num at hhalf
  · have hmod := complete_tripartite_two_two_v2 ha3
    unfold IsHalfConnected at hhalf
    rw [hedge] at hhalf
    have hge4 : 4 ≤ 4 + a * 4 := by omega
    have h16 : 16 ∣ 2 ^ (4 + a * 4) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hge4
      rw [hk, pow_add]
      exact dvd_mul_of_dvd_left (by norm_num) _
    rw [← hhalf] at h16
    have h8 : 8 ∣ connectingCount (joinInd c4Graph a) := by omega
    omega

/-! ### Part 3: Verified computable subset-DP evaluator `dpConnCount` -/

/-- Subset of `Fin n` encoded by the bits of `m`. -/
def maskToFinset (n : ℕ) (m : ℕ) : Finset (Fin n) :=
  univ.filter (fun i : Fin n => m.testBit i.1 = true)

/-- Computable number of edges inside the bitmask `m`. -/
def edgeMaskCount (n : ℕ) (adj : Fin n → Fin n → Bool) (m : ℕ) : ℕ :=
  (((List.finRange n).flatMap fun i =>
    (List.finRange n).map fun j => (i, j)).filter fun p =>
      decide (p.1.1 < p.2.1) && m.testBit p.1.1 && m.testBit p.2.1 && adj p.1 p.2).length

/-- All subset sums of a list of bit-weights `2 ^ i`. -/
def submasks : List ℕ → List ℕ
  | [] => [0]
  | b :: bs =>
    let r := submasks bs
    r ++ r.map (· + b)

/-- One DP step: connected spanning subgraphs on bitmask `m`, given table `tbl` for `0..m-1`. -/
def dpStep (n : ℕ) (eTbl : List ℕ) (tbl : List ℕ) (m : ℕ) : ℕ :=
  match (List.finRange n).filter (fun i => m.testBit i.1) with
  | [] => 0
  | v₀ :: rest =>
    let b₀ := 2 ^ v₀.1
    let restMask := m - b₀
    let proper := (submasks (rest.map (fun i => 2 ^ i.1))).filter (· < restMask)
    let bad := proper.foldl (fun acc s =>
      let t := b₀ + s
      acc + tbl.getD t 0 * 2 ^ (eTbl.getD (m - t) 0)) 0
    2 ^ (eTbl.getD m 0) - bad

/-- Bottom-up table of induced connected spanning subgraph counts for masks `0..k-1`. -/
def dpBuild (n : ℕ) (eTbl : List ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    let tbl := dpBuild n eTbl k
    tbl ++ [dpStep n eTbl tbl k]

/-- Purely computable subset-DP count of connected spanning subgraphs of `(Fin n, adj)`. -/
def dpConnCount (n : ℕ) (adj : Fin n → Fin n → Bool) : ℕ :=
  let eTbl := (List.range (2 ^ n)).map (edgeMaskCount n adj)
  (dpBuild n eTbl (2 ^ n)).getD (2 ^ n - 1) 0

private lemma testBit_add_two_pow_of_false {x k : ℕ} (hk : x.testBit k = false) (j : ℕ) :
    (2 ^ k + x).testBit j = if j = k then true else x.testBit j := by
  have hk_even : (x / 2 ^ k) % 2 = 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at hk
    have : ¬ (x / 2 ^ k) % 2 = 1 := by simpa using hk
    omega
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · have hne : j ≠ k := ne_of_lt hlt
    rw [if_neg hne, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
    rw [hpow, Nat.mul_add_div (Nat.two_pow_pos j)]
    have heven : 2 ∣ 2 ^ (k - j) := dvd_pow_self 2 (by omega)
    obtain ⟨q, hq⟩ := heven
    rw [hq]; simp [Nat.add_mod]
  · rw [if_pos rfl]
    have h1 : (2 ^ j + x) / 2 ^ j = 1 + x / 2 ^ j := by
      have := Nat.mul_add_div (Nat.two_pow_pos j) 1 x
      simpa using this
    rw [h1]
    simp [Nat.add_mod, hk_even]
  · have hne : j ≠ k := ne_of_gt hgt
    rw [if_neg hne, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ j = 2 ^ (j - (k + 1)) * 2 ^ (k + 1) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv1 : (2 ^ k + x) / 2 ^ (k + 1) = x / 2 ^ (k + 1) := by
      have hdecomp : x = (x / 2 ^ (k + 1)) * 2 ^ (k + 1) + x % 2 ^ (k + 1) :=
        (Nat.div_add_mod' x (2 ^ (k + 1))).symm
      have hmod_lt : x % 2 ^ (k + 1) < 2 ^ k := by
        have hq : x / 2 ^ k = 2 * (x / 2 ^ (k + 1)) := by
          rw [pow_succ, ← Nat.div_div_eq_div_mul]
          omega
        have h1 := Nat.div_add_mod' x (2 ^ k)
        have h2 := Nat.div_add_mod' x (2 ^ (k + 1))
        have hltm := Nat.mod_lt x (Nat.two_pow_pos k)
        have h3 : (x / 2 ^ k) * 2 ^ k = (x / 2 ^ (k + 1)) * 2 ^ (k + 1) := by
          rw [hq, pow_succ']; ring
        omega
      have hsum : 2 ^ k + x = (x / 2 ^ (k + 1)) * 2 ^ (k + 1) + (2 ^ k + x % 2 ^ (k + 1)) := by
        omega
      rw [hsum, mul_comm (x / 2 ^ (k + 1)), Nat.mul_add_div (Nat.two_pow_pos (k + 1))]
      have hlt2 : 2 ^ k + x % 2 ^ (k + 1) < 2 ^ (k + 1) := by
        have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
        omega
      rw [Nat.div_eq_of_lt hlt2, add_zero]
    rw [hpow, mul_comm, ← Nat.div_div_eq_div_mul, hdiv1, Nat.div_div_eq_div_mul]

private lemma finset_bit_sum_testBit {n : ℕ} (U : Finset (Fin n)) (i : Fin n) :
    (∑ j ∈ U, (2 : ℕ) ^ j.1).testBit i.1 = decide (i ∈ U) := by
  induction U using Finset.induction_on generalizing i with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have ha_false : (∑ j ∈ s, (2 : ℕ) ^ j.1).testBit a.1 = false := by
      rw [ih a]; simp [ha]
    rw [testBit_add_two_pow_of_false ha_false i.1, ih i]
    by_cases hia : i = a
    · subst hia; simp
    · have hne : i.1 ≠ a.1 := fun h => hia (Fin.ext h)
      simp [hne, hia]

private lemma maskToFinset_sum {n : ℕ} (U : Finset (Fin n)) :
    maskToFinset n (∑ j ∈ U, (2 : ℕ) ^ j.1) = U := by
  ext i
  simp [maskToFinset, finset_bit_sum_testBit]

private lemma sum_two_pow_fin (n : ℕ) : ∑ j : Fin n, (2 : ℕ) ^ j.1 = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ']
    rw [← Finset.mul_sum, ih]
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    omega

private lemma sum_maskToFinset {n m : ℕ} (hm : m < 2 ^ n) :
    ∑ j ∈ maskToFinset n m, (2 : ℕ) ^ j.1 = m := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hkn : k < n
  · let i : Fin n := ⟨k, hkn⟩
    change (∑ j ∈ maskToFinset n m, (2 : ℕ) ^ j.1).testBit i.1 = m.testBit i.1
    rw [finset_bit_sum_testBit]
    simp [maskToFinset]
  · have hsum_lt : ∑ j ∈ maskToFinset n m, (2 : ℕ) ^ j.1 < 2 ^ n := by
      calc
        ∑ j ∈ maskToFinset n m, (2 : ℕ) ^ j.1
            ≤ ∑ j : Fin n, (2 : ℕ) ^ j.1 := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        _ = 2 ^ n - 1 := sum_two_pow_fin n
        _ < 2 ^ n := Nat.sub_lt (Nat.two_pow_pos n) (by omega)
    have hlt1 : ∑ j ∈ maskToFinset n m, (2 : ℕ) ^ j.1 < 2 ^ k :=
      lt_of_lt_of_le hsum_lt (Nat.pow_le_pow_right (by omega) (by omega))
    have hlt2 : m < 2 ^ k :=
      lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

private lemma submasks_toFinset_bijection {n : ℕ} (L : List (Fin n)) (hnod : L.Nodup) :
    (submasks (L.map (fun i => 2 ^ i.1))).Nodup ∧
      ∀ s, s ∈ submasks (L.map (fun i => 2 ^ i.1)) ↔
        ∃ U ⊆ L.toFinset, s = ∑ j ∈ U, (2 : ℕ) ^ j.1 := by
  induction L with
  | nil =>
    refine ⟨by simp [submasks], fun s => ?_⟩
    simp only [List.map_nil, submasks, List.mem_singleton, List.toFinset_nil,
      Finset.subset_empty]
    constructor
    · rintro rfl; exact ⟨∅, rfl, by simp⟩
    · rintro ⟨U, rfl, rfl⟩; simp
  | cons a bs ih =>
    rw [List.nodup_cons] at hnod
    obtain ⟨ih_nod, ih_mem⟩ := ih hnod.2
    have hmem_iff : ∀ s, s ∈ submasks ((a :: bs).map (fun i => 2 ^ i.1)) ↔
        ∃ U ⊆ (a :: bs).toFinset, s = ∑ j ∈ U, (2 : ℕ) ^ j.1 := by
      intro s
      simp only [List.map_cons, submasks, List.mem_append, List.mem_map, ih_mem]
      constructor
      · rintro (⟨U, hU, rfl⟩ | ⟨t, ⟨U, hU, rfl⟩, rfl⟩)
        · exact ⟨U, hU.trans (by intro x hx; simp [List.mem_toFinset.mp hx]), rfl⟩
        · have haU : a ∉ U := fun h => hnod.1 (List.mem_toFinset.mp (hU h))
          refine ⟨insert a U, ?_, ?_⟩
          · intro x hx
            rcases mem_insert.mp hx with rfl | hx'
            · simp
            · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (hU hx')))
          · rw [Finset.sum_insert haU, add_comm]
      · rintro ⟨U, hU, rfl⟩
        by_cases haU : a ∈ U
        · right
          refine ⟨∑ j ∈ U.erase a, (2 : ℕ) ^ j.1, ⟨U.erase a, ?_, rfl⟩, ?_⟩
          · intro x hx
            obtain ⟨hne, hxU⟩ := mem_erase.mp hx
            have := List.mem_toFinset.mp (hU hxU)
            exact List.mem_toFinset.mpr ((List.mem_cons.mp this).resolve_left hne)
          · rw [add_comm, Finset.add_sum_erase U (fun j : Fin n => (2 : ℕ) ^ j.1) haU]
        · left
          refine ⟨U, ?_, rfl⟩
          intro x hx
          have hne : x ≠ a := fun h => haU (h ▸ hx)
          exact List.mem_toFinset.mpr
            ((List.mem_cons.mp (List.mem_toFinset.mp (hU hx))).resolve_left hne)
    refine ⟨?_, hmem_iff⟩
    simp only [List.map_cons, submasks]
    rw [List.nodup_append]
    refine ⟨ih_nod, ih_nod.map (fun _ _ h => Nat.add_right_cancel h), ?_⟩
    intro x hx y hy hxy
    subst hxy
    obtain ⟨U, hU, rfl⟩ := (ih_mem x).mp hx
    obtain ⟨t, ht, heq⟩ := List.mem_map.mp hy
    obtain ⟨V, hV, rfl⟩ := (ih_mem t).mp ht
    have haU : a ∉ U := fun h => hnod.1 (List.mem_toFinset.mp (hU h))
    have haV : a ∉ V := fun h => hnod.1 (List.mem_toFinset.mp (hV h))
    have hbit := congrArg (fun z => z.testBit a.1) heq
    rw [finset_bit_sum_testBit] at hbit
    have hbit2 : (∑ j ∈ V, (2 : ℕ) ^ j.1 + 2 ^ a.1).testBit a.1 = true := by
      rw [add_comm, ← Finset.sum_insert (f := fun j : Fin n => (2 : ℕ) ^ j.1) haV, finset_bit_sum_testBit]
      simp
    simp [haU, hbit2] at hbit

private lemma edgeMaskCount_eq {n : ℕ} (G : SimpleGraph (Fin n))
    (adj : Fin n → Fin n → Bool) (hadj : ∀ u v, G.Adj u v ↔ adj u v = true)
    (m : ℕ) :
    edgeMaskCount n adj m = (G.induce (maskToFinset n m : Set (Fin n))).edgeSet.ncard := by
  let S := maskToFinset n m
  have h1 : (G.induce (S : Set (Fin n))).edgeSet.ncard =
      ((univ : Finset (Fin n × Fin n)).filter
        (fun p => p.1 < p.2 ∧ p.1 ∈ S ∧ p.2 ∈ S ∧ G.Adj p.1 p.2)).card := by
    rw [← Set.ncard_coe_finset]
    symm
    refine Set.ncard_congr (fun p hp =>
      s((⟨p.1, (mem_filter.mp hp).2.2.1⟩ : (S : Set (Fin n))),
        (⟨p.2, (mem_filter.mp hp).2.2.2.1⟩ : (S : Set (Fin n))))) ?_ ?_ ?_
    · intro p hp
      exact (mem_edgeSet _).mpr (mem_filter.mp hp).2.2.2.2
    · intro p q hp hq heq
      have hp1 := (mem_filter.mp hp).2.1
      have hq1 := (mem_filter.mp hq).2.1
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2)
      · have e1 : p.1 = q.2 := congrArg Subtype.val h1
        have e2 : p.2 = q.1 := congrArg Subtype.val h2
        rw [e1, e2] at hp1
        exact (lt_asymm hp1 hq1).elim
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u.1 v.1 := (mem_edgeSet _).mp he
        rcases lt_trichotomy u.1 v.1 with hlt | heq | hgt
        · refine ⟨(u.1, v.1), mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hlt, u.2, v.2, huv⟩), rfl⟩
        · exact (huv.ne heq).elim
        · refine ⟨(v.1, u.1), mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hgt, v.2, u.2, huv.symm⟩),
            Sym2.eq_swap⟩
  rw [h1]
  unfold edgeMaskCount
  let L := (List.finRange n).flatMap fun i => (List.finRange n).map fun j => (i, j)
  have hLnod : L.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun i _ => (List.nodup_finRange n).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
    exact (List.nodup_finRange n).imp fun {i j} hij => by
      intro p hp1 hp2
      obtain ⟨_, _, h1⟩ := List.mem_map.mp hp1
      obtain ⟨_, _, h2⟩ := List.mem_map.mp hp2
      exact hij ((Prod.mk.inj (h1.trans h2.symm)).1)
  have hLmem : ∀ p : Fin n × Fin n, p ∈ L := fun p =>
    List.mem_flatMap.mpr ⟨p.1, List.mem_finRange _, List.mem_map.mpr ⟨p.2, List.mem_finRange _, rfl⟩⟩
  rw [← List.toFinset_card_of_nodup (hLnod.filter _)]
  congr 1
  ext p
  simp only [List.mem_toFinset, List.mem_filter, hLmem p, true_and, mem_filter, mem_univ,
    Bool.and_eq_true, decide_eq_true_eq, S, maskToFinset, hadj]
  tauto

/-- Exact component-of-root decomposition of spanning subgraphs of an induced subgraph. -/
private lemma induced_connCount_rec {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) {v₀ : Fin n} (hv₀ : v₀ ∈ S) :
    2 ^ (G.induce (S : Set (Fin n))).edgeSet.ncard =
      ∑ T ∈ S.powerset.filter (fun T => v₀ ∈ T),
        connCount (G.induce (T : Set (Fin n))) *
          2 ^ (G.induce ((S \ T : Finset (Fin n)) : Set (Fin n))).edgeSet.ncard := by
  let GS := G.induce (S : Set (Fin n))
  have hlhs : 2 ^ GS.edgeSet.ncard = ({H : SimpleGraph S | H ≤ GS} : Set _).ncard :=
    (all_subgraphs_card GS).symm
  rw [hlhs, Set.ncard_eq_toFinset_card']
  let allH : Finset (SimpleGraph S) := ({H : SimpleGraph S | H ≤ GS} : Set _).toFinset
  let compOf : SimpleGraph S → Finset (Fin n) := fun H =>
    S.filter (fun u => ∃ hu : u ∈ S, H.Reachable ⟨v₀, hv₀⟩ ⟨u, hu⟩)
  have hmaps : ∀ H ∈ allH, compOf H ∈ S.powerset.filter (fun T => v₀ ∈ T) := by
    intro H _
    rw [mem_filter, mem_powerset]
    refine ⟨filter_subset _ _, mem_filter.mpr ⟨hv₀, hv₀, SimpleGraph.Reachable.refl _⟩⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun T hT => ?_
  obtain ⟨hTS, hv₀T⟩ := mem_filter.mp hT
  have hTS' : T ⊆ S := mem_powerset.mp hTS
  let GT := G.induce (T : Set (Fin n))
  let GR := G.induce ((S \ T : Finset (Fin n)) : Set (Fin n))
  have hcard_prod :
      connCount GT * 2 ^ GR.edgeSet.ncard =
        (({H₁ : SimpleGraph T | H₁ ≤ GT ∧ H₁.Connected} : Set _).toFinset ×ˢ
          ({H₂ : SimpleGraph (S \ T : Finset (Fin n)) | H₂ ≤ GR} : Set _).toFinset).card := by
    rw [card_product, ← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card',
      ← all_subgraphs_card GR]
    rfl
  rw [hcard_prod]
  let restrictT : SimpleGraph S → SimpleGraph T := fun H =>
    { Adj := fun a b => H.Adj ⟨a.1, hTS' a.2⟩ ⟨b.1, hTS' b.2⟩
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  let restrictR : SimpleGraph S → SimpleGraph (S \ T : Finset (Fin n)) := fun H =>
    { Adj := fun a b => H.Adj ⟨a.1, (mem_sdiff.mp a.2).1⟩ ⟨b.1, (mem_sdiff.mp b.2).1⟩
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  let glue : SimpleGraph T → SimpleGraph (S \ T : Finset (Fin n)) → SimpleGraph S :=
    fun H₁ H₂ =>
      { Adj := fun x y =>
          (∃ (hx : x.1 ∈ T) (hy : y.1 ∈ T), H₁.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩) ∨
          (∃ (hx : x.1 ∈ S \ T) (hy : y.1 ∈ S \ T), H₂.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩)
        symm := ⟨by
          rintro x y (⟨hx, hy, h⟩ | ⟨hx, hy, h⟩)
          · exact Or.inl ⟨hy, hx, h.symm⟩
          · exact Or.inr ⟨hy, hx, h.symm⟩⟩
        loopless := ⟨by
          rintro x (⟨hx, _, h⟩ | ⟨hx, _, h⟩)
          · exact h.ne rfl
          · exact h.ne rfl⟩ }
  refine Finset.card_bij (fun H _ => (restrictT H, restrictR H)) ?_ ?_ ?_
  · intro H hH
    obtain ⟨hHall, hcomp⟩ := mem_filter.mp hH
    have hHle : H ≤ GS := Set.mem_toFinset.mp hHall
    rw [mem_product, Set.mem_toFinset, Set.mem_toFinset]
    refine ⟨⟨fun a b hab => hHle hab, ?_⟩, fun a b hab => hHle hab⟩
    have : Nonempty T := ⟨⟨v₀, hv₀T⟩⟩
    refine SimpleGraph.Connected.mk fun a b => ?_
    have hreach : ∀ c : T, (restrictT H).Reachable ⟨v₀, hv₀T⟩ c := by
      intro c
      have hcT : c.1 ∈ compOf H := hcomp.symm ▸ c.2
      obtain ⟨_, _, hrc⟩ := mem_filter.mp hcT
      obtain ⟨w⟩ := hrc
      have hwalk : ∀ {x y : S} (p : H.Walk x y), H.Reachable ⟨v₀, hv₀⟩ x →
          ∃ (hx : x.1 ∈ T) (hy : y.1 ∈ T), (restrictT H).Reachable ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
        intro x y p
        induction p with
        | @nil u =>
          intro hru
          have huT : u.1 ∈ T := hcomp ▸ mem_filter.mpr ⟨u.2, u.2, hru⟩
          exact ⟨huT, huT, SimpleGraph.Reachable.refl _⟩
        | @cons u v w huv p ih =>
          intro hru
          have hrv : H.Reachable ⟨v₀, hv₀⟩ v := hru.trans huv.reachable
          obtain ⟨hvT, hwT, hvw⟩ := ih hrv
          have huT : u.1 ∈ T := hcomp ▸ mem_filter.mpr ⟨u.2, u.2, hru⟩
          exact ⟨huT, hwT, (show (restrictT H).Adj ⟨u.1, huT⟩ ⟨v.1, hvT⟩ from huv).reachable.trans hvw⟩
      obtain ⟨_, _, hr⟩ := hwalk w (SimpleGraph.Reachable.refl _)
      exact hr
    exact (hreach a).symm.trans (hreach b)
  · intro H hH H' hH' heq
    obtain ⟨hHall, hcomp⟩ := mem_filter.mp hH
    obtain ⟨hHall', hcomp'⟩ := mem_filter.mp hH'
    have heq1 : restrictT H = restrictT H' := (Prod.mk.inj heq).1
    have heq2 : restrictR H = restrictR H' := (Prod.mk.inj heq).2
    have hno_cross : ∀ (K : SimpleGraph S), compOf K = T → ∀ x y : S,
        x.1 ∈ T → y.1 ∉ T → ¬ K.Adj x y := by
      intro K hK x y hxT hyT hxy
      have hrx : K.Reachable ⟨v₀, hv₀⟩ x := by
        have := mem_filter.mp (hK.symm ▸ hxT)
        exact this.2.2
      have hry : K.Reachable ⟨v₀, hv₀⟩ y := hrx.trans hxy.reachable
      have hyin : y.1 ∈ T := hK ▸ mem_filter.mpr ⟨y.2, y.2, hry⟩
      exact hyT hyin
    ext x y
    by_cases hx : x.1 ∈ T <;> by_cases hy : y.1 ∈ T
    · have h := congrFun (congrFun (congrArg SimpleGraph.Adj heq1) ⟨x.1, hx⟩) ⟨y.1, hy⟩
      simpa [restrictT] using h
    · simp [hno_cross H hcomp x y hx hy, hno_cross H' hcomp' x y hx hy]
    · exact iff_of_false
        (fun h => hno_cross H hcomp y x hy hx h.symm)
        (fun h => hno_cross H' hcomp' y x hy hx h.symm)
    · have hxR : x.1 ∈ S \ T := mem_sdiff.mpr ⟨x.2, hx⟩
      have hyR : y.1 ∈ S \ T := mem_sdiff.mpr ⟨y.2, hy⟩
      have h := congrFun (congrFun (congrArg SimpleGraph.Adj heq2) ⟨x.1, hxR⟩) ⟨y.1, hyR⟩
      simpa [restrictR] using h
  · intro pair hpair
    obtain ⟨h1, h2⟩ := mem_product.mp hpair
    obtain ⟨h1le, h1conn⟩ := Set.mem_toFinset.mp h1
    have h2le : pair.2 ≤ GR := Set.mem_toFinset.mp h2
    refine ⟨glue pair.1 pair.2, ?_, ?_⟩
    · rw [mem_filter]
      refine ⟨Set.mem_toFinset.mpr ?_, ?_⟩
      · rintro x y (⟨hx, hy, hab⟩ | ⟨hx, hy, hab⟩)
        · exact h1le hab
        · exact h2le hab
      · ext u
        simp only [compOf, mem_filter]
        constructor
        · rintro ⟨huS, _, hreach⟩
          obtain ⟨w⟩ := hreach
          have hstay : ∀ {x y : S} (p : (glue pair.1 pair.2).Walk x y), x.1 ∈ T → y.1 ∈ T := by
            intro x y p
            induction p with
            | nil => intro h; exact h
            | @cons a b c hab _ ih =>
              intro ha
              rcases hab with ⟨_, hb, _⟩ | ⟨haR, _, _⟩
              · exact ih hb
              · exact ((mem_sdiff.mp haR).2 ha).elim
          exact hstay w hv₀T
        · intro huT
          refine ⟨hTS' huT, hTS' huT, ?_⟩
          obtain ⟨w⟩ := h1conn ⟨v₀, hv₀T⟩ ⟨u, huT⟩
          have hlift : ∀ {a b : T} (p : pair.1.Walk a b),
              (glue pair.1 pair.2).Reachable ⟨a.1, hTS' a.2⟩ ⟨b.1, hTS' b.2⟩ := by
            intro a b p
            induction p with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons a b c hab _ ih =>
              have hstep : (glue pair.1 pair.2).Adj ⟨a.1, hTS' a.2⟩ ⟨b.1, hTS' b.2⟩ :=
                Or.inl ⟨a.2, b.2, hab⟩
              exact hstep.reachable.trans ih
          exact hlift w
    · apply Prod.ext
      · ext a b
        simp only [restrictT, glue]
        constructor
        · rintro (⟨_, _, h⟩ | ⟨ha, _, _⟩)
          · exact h
          · exact ((mem_sdiff.mp ha).2 a.2).elim
        · intro h; exact Or.inl ⟨a.2, b.2, h⟩
      · ext a b
        simp only [restrictR, glue]
        constructor
        · rintro (⟨ha, _, _⟩ | ⟨_, _, h⟩)
          · exact ((mem_sdiff.mp a.2).2 ha).elim
          · exact h
        · intro h; exact Or.inr ⟨a.2, b.2, h⟩

private lemma induced_connCount_eq_sub {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) {v₀ : Fin n} (hv₀ : v₀ ∈ S) :
    connCount (G.induce (S : Set (Fin n))) =
      2 ^ (G.induce (S : Set (Fin n))).edgeSet.ncard -
        ∑ T ∈ S.powerset.filter (fun T => v₀ ∈ T ∧ T ≠ S),
          connCount (G.induce (T : Set (Fin n))) *
            2 ^ (G.induce ((S \ T : Finset (Fin n)) : Set (Fin n))).edgeSet.ncard := by
  have hrec := induced_connCount_rec G S hv₀
  have hSmem : S ∈ S.powerset.filter (fun T => v₀ ∈ T) :=
    mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hv₀⟩
  have hsplit : (S.powerset.filter (fun T => v₀ ∈ T)).erase S =
      S.powerset.filter (fun T => v₀ ∈ T ∧ T ≠ S) := by
    ext T
    simp only [mem_erase, mem_filter]
    tauto
  rw [← Finset.add_sum_erase _ _ hSmem, hsplit] at hrec
  have hempty : (G.induce ((S \ S : Finset (Fin n)) : Set (Fin n))).edgeSet.ncard = 0 := by
    have h0 : (G.induce ((S \ S : Finset (Fin n)) : Set (Fin n))).edgeSet = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ u _ => exact (Finset.notMem_empty u.1 (by simpa using u.2)).elim
    rw [h0, Set.ncard_empty]
  rw [hempty, pow_zero, mul_one] at hrec
  omega

private lemma dpBuild_length (n : ℕ) (eTbl : List ℕ) (k : ℕ) :
    (dpBuild n eTbl k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [dpBuild, ih]

private lemma list_getD_append {α : Type*} (l₁ l₂ : List α) (i : ℕ) (d : α) :
    (l₁ ++ l₂).getD i d = if i < l₁.length then l₁.getD i d else l₂.getD (i - l₁.length) d := by
  simp only [List.getD_eq_getElem?_getD]
  split_ifs with h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right (Nat.le_of_not_lt h)]

private lemma list_foldl_add {α : Type*} (L : List α) (f : α → ℕ) (init : ℕ) :
    L.foldl (fun acc x => acc + f x) init = init + (L.map f).sum := by
  induction L generalizing init with
  | nil => simp
  | cons a bs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

private lemma dpBuild_correct {n : ℕ} (G : SimpleGraph (Fin n))
    (adj : Fin n → Fin n → Bool) (hadj : ∀ u v, G.Adj u v ↔ adj u v = true) :
    let eTbl := (List.range (2 ^ n)).map (edgeMaskCount n adj)
    ∀ k ≤ 2 ^ n, ∀ m < k,
      (dpBuild n eTbl k).getD m 0 = connCount (G.induce (maskToFinset n m : Set (Fin n))) := by
  intro eTbl k hk
  have heTbl : ∀ t < 2 ^ n, eTbl.getD t 0 = (G.induce (maskToFinset n t : Set (Fin n))).edgeSet.ncard := by
    intro t ht
    simp only [eTbl, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht,
      Option.map_some, Option.getD_some]
    exact edgeMaskCount_eq G adj hadj t
  induction k with
  | zero => intro m hm; omega
  | succ k ih =>
    intro m hm
    simp only [dpBuild, list_getD_append, dpBuild_length]
    split_ifs with hmk
    · exact ih (by omega) m hmk
    · have hmeq : m = k := by omega
      subst m
      simp only [Nat.sub_self, List.getD_cons_zero]
      have hk_lt : k < 2 ^ n := by omega
      unfold dpStep
      set bits := (List.finRange n).filter (fun i => k.testBit i.1) with hbits_def
      cases hbits : bits with
      | nil =>
        have hk0 : maskToFinset n k = ∅ := by
          ext i
          simp only [maskToFinset, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          intro htb
          have hmem : i ∈ bits := List.mem_filter.mpr ⟨List.mem_finRange i, htb⟩
          rw [hbits] at hmem
          simp at hmem
        have hnc : connCount (G.induce (maskToFinset n k : Set (Fin n))) = 0 := by
          rw [hk0]
          have hem : {H : SimpleGraph ((∅ : Finset (Fin n)) : Set (Fin n)) |
              H ≤ G.induce ((∅ : Finset (Fin n)) : Set (Fin n)) ∧ H.Connected} = ∅ := by
            ext H
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
            intro _ hconn
            exact (Finset.notMem_empty hconn.nonempty.some.1 hconn.nonempty.some.2)
          unfold connCount
          rw [hem, Set.ncard_empty]
        exact hnc.symm
      | cons v₀ rest =>
        have hbits_nod : (v₀ :: rest).Nodup := hbits ▸ (List.nodup_finRange n).filter _
        rw [List.nodup_cons] at hbits_nod
        have hv₀_mem : v₀ ∈ maskToFinset n k := by
          have : v₀ ∈ bits := hbits.symm ▸ List.mem_cons_self
          exact mem_filter.mpr ⟨mem_univ _, (List.mem_filter.mp this).2⟩
        have hrest_toFinset : rest.toFinset = (maskToFinset n k).erase v₀ := by
          ext i
          simp only [List.mem_toFinset, mem_erase, maskToFinset, mem_filter, mem_univ, true_and]
          constructor
          · intro hi
            have hi' : i ∈ v₀ :: rest := List.mem_cons_of_mem _ hi
            rw [← hbits] at hi'
            exact ⟨fun h => hbits_nod.1 (h ▸ hi), (List.mem_filter.mp hi').2⟩
          · rintro ⟨hne, htb⟩
            have hi' : i ∈ bits := List.mem_filter.mpr ⟨List.mem_finRange i, htb⟩
            rw [hbits] at hi'
            exact (List.mem_cons.mp hi').resolve_left hne
        have hrest_sum : ∑ j ∈ rest.toFinset, (2 : ℕ) ^ j.1 = k - 2 ^ v₀.1 := by
          rw [hrest_toFinset]
          have h1 := Finset.add_sum_erase (maskToFinset n k) (fun j : Fin n => (2 : ℕ) ^ j.1) hv₀_mem
          rw [sum_maskToFinset hk_lt] at h1
          omega
        have hb0_le : 2 ^ v₀.1 ≤ k := by
          have h1 := Finset.add_sum_erase (maskToFinset n k) (fun j : Fin n => (2 : ℕ) ^ j.1) hv₀_mem
          rw [sum_maskToFinset hk_lt] at h1
          omega
        rw [induced_connCount_eq_sub G (maskToFinset n k) hv₀_mem, heTbl k hk_lt]
        dsimp only
        congr 1
        rw [list_foldl_add, zero_add]
        obtain ⟨hsub_nod, hsub_mem⟩ := submasks_toFinset_bijection rest hbits_nod.2
        let proper := (submasks (rest.map (fun i => 2 ^ i.1))).filter (· < k - 2 ^ v₀.1)
        have hprop_nod : proper.Nodup := hsub_nod.filter _
        rw [← List.sum_toFinset _ hprop_nod]
        refine Finset.sum_bij (fun s _ => maskToFinset n (2 ^ v₀.1 + s)) ?_ ?_ ?_ ?_
        · intro s hs
          have hs' := List.mem_filter.mp (List.mem_toFinset.mp hs)
          obtain ⟨U, hU, rfl⟩ := (hsub_mem s).mp hs'.1
          have hlt_s : ∑ j ∈ U, (2 : ℕ) ^ j.1 < k - 2 ^ v₀.1 := decide_eq_true_eq.mp hs'.2
          have hv0U : v₀ ∉ U := fun h => hbits_nod.1 (List.mem_toFinset.mp (hU h))
          have hins : 2 ^ v₀.1 + ∑ j ∈ U, (2 : ℕ) ^ j.1 = ∑ j ∈ insert v₀ U, (2 : ℕ) ^ j.1 :=
            (Finset.sum_insert (f := fun j : Fin n => (2 : ℕ) ^ j.1) hv0U).symm
          rw [hins, maskToFinset_sum]
          rw [mem_filter, mem_powerset]
          refine ⟨?_, mem_insert_self _ _, ?_⟩
          · intro x hx
            rcases mem_insert.mp hx with rfl | hxU
            · exact hv₀_mem
            · exact (mem_erase.mp (hrest_toFinset ▸ hU hxU)).2
          · intro heq
            have hUe : U = rest.toFinset := by
              rw [hrest_toFinset, ← heq, Finset.erase_insert hv0U]
            rw [hUe, hrest_sum] at hlt_s
            exact lt_irrefl _ hlt_s
        · intro s₁ hs₁ s₂ hs₂ heq
          have h1 := List.mem_filter.mp (List.mem_toFinset.mp hs₁)
          have h2 := List.mem_filter.mp (List.mem_toFinset.mp hs₂)
          have hlt1 : 2 ^ v₀.1 + s₁ < 2 ^ n := by
            have := decide_eq_true_eq.mp h1.2; omega
          have hlt2 : 2 ^ v₀.1 + s₂ < 2 ^ n := by
            have := decide_eq_true_eq.mp h2.2; omega
          have hsum_eq := congrArg (fun S => ∑ j ∈ S, (2 : ℕ) ^ j.1) heq
          rw [sum_maskToFinset hlt1, sum_maskToFinset hlt2] at hsum_eq
          omega
        · intro T hT
          obtain ⟨hTS, hv₀T, hTne⟩ := mem_filter.mp hT
          have hTS' : T ⊆ maskToFinset n k := mem_powerset.mp hTS
          let U := T.erase v₀
          have hUsub : U ⊆ rest.toFinset := by
            rw [hrest_toFinset]
            exact Finset.erase_subset_erase v₀ hTS'
          let s := ∑ j ∈ U, (2 : ℕ) ^ j.1
          have hU_lt : s < k - 2 ^ v₀.1 := by
            have hle : s ≤ ∑ j ∈ rest.toFinset, (2 : ℕ) ^ j.1 :=
              Finset.sum_le_sum_of_subset hUsub
            rw [hrest_sum] at hle
            by_contra hnot
            have heq_sum : s = ∑ j ∈ rest.toFinset, (2 : ℕ) ^ j.1 := by omega
            have hUeq : U = rest.toFinset := by
              rw [← maskToFinset_sum U, ← maskToFinset_sum rest.toFinset]
              exact congrArg (maskToFinset n) heq_sum
            have hTeq : T = maskToFinset n k := by
              rw [← Finset.insert_erase hv₀T, show T.erase v₀ = U from rfl, hUeq,
                hrest_toFinset, Finset.insert_erase hv₀_mem]
            exact hTne hTeq
          refine ⟨s, List.mem_toFinset.mpr (List.mem_filter.mpr
            ⟨(hsub_mem s).mpr ⟨U, hUsub, rfl⟩, decide_eq_true hU_lt⟩), ?_⟩
          have hv0U : v₀ ∉ U := Finset.notMem_erase v₀ T
          have hins : 2 ^ v₀.1 + s = ∑ j ∈ T, (2 : ℕ) ^ j.1 := by
            dsimp only [s]
            rw [← Finset.sum_insert (f := fun j : Fin n => (2 : ℕ) ^ j.1) hv0U, Finset.insert_erase hv₀T]
          rw [hins, maskToFinset_sum]
        · intro s hs
          have hs' := List.mem_filter.mp (List.mem_toFinset.mp hs)
          obtain ⟨U, hU, rfl⟩ := (hsub_mem s).mp hs'.1
          have hlt_s : ∑ j ∈ U, (2 : ℕ) ^ j.1 < k - 2 ^ v₀.1 := decide_eq_true_eq.mp hs'.2
          have ht_lt_k : 2 ^ v₀.1 + ∑ j ∈ U, (2 : ℕ) ^ j.1 < k := by omega
          have hmt_lt : k - (2 ^ v₀.1 + ∑ j ∈ U, (2 : ℕ) ^ j.1) < 2 ^ n :=
            lt_of_le_of_lt (Nat.sub_le _ _) hk_lt
          rw [ih (by omega) _ ht_lt_k, heTbl _ hmt_lt]
          congr 2
          have hv0U : v₀ ∉ U := fun h => hbits_nod.1 (List.mem_toFinset.mp (hU h))
          have hTsub : insert v₀ U ⊆ maskToFinset n k := by
            intro x hx
            rcases mem_insert.mp hx with rfl | hxU
            · exact hv₀_mem
            · exact (mem_erase.mp (hrest_toFinset ▸ hU hxU)).2
          have hins : 2 ^ v₀.1 + ∑ j ∈ U, (2 : ℕ) ^ j.1 = ∑ j ∈ insert v₀ U, (2 : ℕ) ^ j.1 :=
            (Finset.sum_insert (f := fun j : Fin n => (2 : ℕ) ^ j.1) hv0U).symm
          have hdiff : k - (2 ^ v₀.1 + ∑ j ∈ U, (2 : ℕ) ^ j.1) =
              ∑ j ∈ (maskToFinset n k) \ insert v₀ U, (2 : ℕ) ^ j.1 := by
            have hadd := Finset.sum_sdiff hTsub (f := fun j : Fin n => (2 : ℕ) ^ j.1)
            rw [sum_maskToFinset hk_lt] at hadd
            rw [hins]; omega
          rw [hdiff, hins, maskToFinset_sum, maskToFinset_sum]

/-- For every finite simple graph `G : SimpleGraph (Fin n)` represented by a Boolean
adjacency matrix `adj`, `connectingCount G = dpConnCount n adj`. -/
theorem connCount_eq_dpConnCount {n : ℕ} (G : SimpleGraph (Fin n))
    (adj : Fin n → Fin n → Bool) (hadj : ∀ u v, G.Adj u v ↔ adj u v = true) :
    connectingCount G = dpConnCount n adj := by
  unfold dpConnCount
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hcor := dpBuild_correct G adj hadj (2 ^ n) le_rfl (2 ^ n - 1) (by omega)
  rw [hcor]
  have huniv : maskToFinset n (2 ^ n - 1) = univ := by
    ext i
    simp [maskToFinset, Nat.testBit_two_pow_sub_one]
  rw [huniv, Finset.coe_univ, ← connCount_eq_connectingCount]
  let e : G.induce (Set.univ : Set (Fin n)) ≃g G :=
    { toEquiv := Equiv.Set.univ (Fin n)
      map_rel_iff' := Iff.rfl }
  unfold connCount
  refine Set.ncard_congr (fun H _ => H.comap e) ?_ ?_ ?_
  · intro H ⟨hHle, hHc⟩
    refine ⟨fun a b hab => hHle hab, ?_⟩
    have : Nonempty (Set.univ : Set (Fin n)) := ⟨⟨hHc.nonempty.some, trivial⟩⟩
    exact SimpleGraph.Connected.mk fun a b => by
      obtain ⟨w⟩ := hHc (e a) (e b)
      have hlift : ∀ {x y : Fin n} (p : H.Walk x y),
          (H.comap e).Reachable (e.symm x) (e.symm y) := by
        intro x y p
        induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy _ ih =>
          have hadj' : (H.comap e).Adj (e.symm x) (e.symm y) := by
            change H.Adj (e (e.symm x)) (e (e.symm y))
            simpa using hxy
          exact hadj'.reachable.trans ih
      simpa using hlift w
  · intro H₁ H₂ _ _ heq
    ext x y
    have h := congrFun (congrFun (congrArg SimpleGraph.Adj heq) (e.symm x)) (e.symm y)
    simpa [SimpleGraph.comap] using h
  · intro K ⟨hKle, hKc⟩
    have : Nonempty (Fin n) := ⟨(hKc.nonempty.some : (Set.univ : Set (Fin n))).1⟩
    refine ⟨K.comap e.symm, ⟨fun x y hxy => hKle hxy, ?_⟩, ?_⟩
    · exact SimpleGraph.Connected.mk fun x y => by
        obtain ⟨w⟩ := hKc (e.symm x) (e.symm y)
        have hlift : ∀ {a b : (Set.univ : Set (Fin n))} (p : K.Walk a b),
            (K.comap e.symm).Reachable (e a) (e b) := by
          intro a b p
          induction p with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons a b c hab _ ih =>
            have hadj' : (K.comap e.symm).Adj (e a) (e b) := by
              change K.Adj (e.symm (e a)) (e.symm (e b))
              simpa using hab
            exact hadj'.reachable.trans ih
        simpa using hlift w
    · ext a b
      simp [SimpleGraph.comap]

/-! ### Part 4: Isomorphism-monotonicity bridge & complete classification for `n ≤ 6` -/

private lemma connectingCount_comap_perm {n : ℕ} (G : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin n)) :
    connectingCount (G.comap σ) = connectingCount G := by
  rw [← connCount_eq_connectingCount, ← connCount_eq_connectingCount]
  unfold connCount
  refine Set.ncard_congr (fun H _ => H.comap σ.symm) ?_ ?_ ?_
  · intro H ⟨hHle, hHc⟩
    refine ⟨fun x y hxy => ?_, ?_⟩
    · have := hHle hxy
      change G.Adj (σ (σ.symm x)) (σ (σ.symm y)) at this
      simpa using this
    · have : Nonempty (Fin n) := hHc.nonempty
      exact SimpleGraph.Connected.mk fun x y => by
        obtain ⟨w⟩ := hHc (σ.symm x) (σ.symm y)
        have hlift : ∀ {a b : Fin n} (p : H.Walk a b),
            (H.comap σ.symm).Reachable (σ a) (σ b) := by
          intro a b p
          induction p with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons a b c hab _ ih =>
            have h1 : (H.comap σ.symm).Adj (σ a) (σ b) := by
              change H.Adj (σ.symm (σ a)) (σ.symm (σ b))
              simpa using hab
            exact h1.reachable.trans ih
        simpa using hlift w
  · intro H₁ H₂ _ _ heq
    ext a b
    have h := congrFun (congrFun (congrArg SimpleGraph.Adj heq) (σ a)) (σ b)
    simpa [SimpleGraph.comap] using h
  · intro K ⟨hKle, hKc⟩
    have : Nonempty (Fin n) := hKc.nonempty
    refine ⟨K.comap σ, ⟨fun a b hab => hKle hab, ?_⟩, ?_⟩
    · exact SimpleGraph.Connected.mk fun a b => by
        obtain ⟨w⟩ := hKc (σ a) (σ b)
        have hlift : ∀ {x y : Fin n} (p : K.Walk x y),
            (K.comap σ).Reachable (σ.symm x) (σ.symm y) := by
          intro x y p
          induction p with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons x y z hxy _ ih =>
            have h1 : (K.comap σ).Adj (σ.symm x) (σ.symm y) := by
              change K.Adj (σ (σ.symm x)) (σ (σ.symm y))
              simpa using hxy
            exact h1.reachable.trans ih
        simpa using hlift w
    · ext x y
      simp [SimpleGraph.comap]

private lemma edgeSet_ncard_comap_perm {n : ℕ} (G : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin n)) :
    (G.comap σ).edgeSet.ncard = G.edgeSet.ncard := by
  refine Set.ncard_congr (fun e _ => Sym2.map σ e) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | _ u v => exact (mem_edgeSet G).mpr ((mem_edgeSet _).mp he)
  · intro e₁ e₂ _ _ heq
    have h := congrArg (Sym2.map σ.symm) heq
    simpa [Sym2.map_map] using h
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      refine ⟨s(σ.symm x, σ.symm y), ?_, by simp⟩
      change G.Adj (σ (σ.symm x)) (σ (σ.symm y))
      simpa using (mem_edgeSet G).mp he

private lemma connected_comap_perm {n : ℕ} {G : SimpleGraph (Fin n)} (σ : Equiv.Perm (Fin n))
    (hGc : G.Connected) : (G.comap σ).Connected := by
  have : Nonempty (Fin n) := hGc.nonempty
  refine SimpleGraph.Connected.mk fun a b => ?_
  obtain ⟨w⟩ := hGc (σ a) (σ b)
  have hlift : ∀ {x y : Fin n} (p : G.Walk x y), (G.comap σ).Reachable (σ.symm x) (σ.symm y) := by
    intro x y p
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y z hxy _ ih =>
      have h1 : (G.comap σ).Adj (σ.symm x) (σ.symm y) := by
        change G.Adj (σ (σ.symm x)) (σ (σ.symm y)); simpa using hxy
      exact h1.reachable.trans ih
  simpa using hlift w

private lemma not_half_of_subgraph_iso {n : ℕ} {G K : SimpleGraph (Fin n)}
    (σ : Equiv.Perm (Fin n))
    (hsub : ∀ u v, G.Adj (σ u) (σ v) → K.Adj u v)
    (hlt : 2 * connectingCount K < 2 ^ K.edgeSet.ncard) :
    ¬ IsHalfConnected G := by
  intro hhalf
  have hGc : G.Connected := half_connected_is_connected hhalf
  have hcomap_c : (G.comap σ).Connected := connected_comap_perm σ hGc
  have hle : G.comap σ ≤ K := fun u v huv => hsub u v huv
  have hnot := (subgraph_lt_half_not_half hcomap_c hlt hle).2
  apply hnot
  unfold IsHalfConnected at hhalf ⊢
  rw [connectingCount_comap_perm, edgeSet_ncard_comap_perm]
  exact hhalf

private lemma not_half_of_supergraph_iso {n : ℕ} {G K : SimpleGraph (Fin n)}
    (σ : Equiv.Perm (Fin n))
    (hsup : ∀ u v, K.Adj u v → G.Adj (σ u) (σ v))
    (hKc : K.Connected)
    (hgt : 2 ^ K.edgeSet.ncard < 2 * connectingCount K) :
    ¬ IsHalfConnected G := by
  intro hhalf
  have hle : K ≤ G.comap σ := fun u v huv => hsup u v huv
  have hnot := (supergraph_gt_half_not_half hKc hgt hle).2
  apply hnot
  unfold IsHalfConnected at hhalf ⊢
  rw [connectingCount_comap_perm, edgeSet_ncard_comap_perm]
  exact hhalf

/-- Build a graph on `Fin n` from a list of undirected forbidden/complement edges. -/
private def fromEdgeList (n : ℕ) (es : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ (es.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)) = true
  symm := ⟨fun u v ⟨hne, h⟩ => by
    refine ⟨hne.symm, ?_⟩
    simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h ⊢
    rcases h with ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨e, he, Or.inr ⟨h1, h2⟩⟩
    · exact ⟨e, he, Or.inl ⟨h1, h2⟩⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

/-- Complement of `fromEdgeList n es` on `Fin n`. -/
private def compOfEdges (n : ℕ) (es : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ¬ (es.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)) = true
  symm := ⟨fun u v ⟨hne, h⟩ => by
    refine ⟨hne.symm, fun h' => h ?_⟩
    simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h' ⊢
    rcases h' with ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨e, he, Or.inr ⟨h1, h2⟩⟩
    · exact ⟨e, he, Or.inl ⟨h1, h2⟩⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

private def compAdjBool (n : ℕ) (es : List (Fin n × Fin n)) (u v : Fin n) : Bool :=
  (u != v) && !(es.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))

private lemma compOfEdges_adj_iff (n : ℕ) (es : List (Fin n × Fin n)) (u v : Fin n) :
    (compOfEdges n es).Adj u v ↔ compAdjBool n es u v = true := by
  simp [compOfEdges, compAdjBool]

private lemma compOfEdges_edge_card (n : ℕ) (es : List (Fin n × Fin n)) :
    (compOfEdges n es).edgeSet.ncard = edgeMaskCount n (compAdjBool n es) (2 ^ n - 1) := by
  rw [edgeMaskCount_eq (compOfEdges n es) (compAdjBool n es) (compOfEdges_adj_iff n es)]
  have huniv : maskToFinset n (2 ^ n - 1) = univ := by
    ext i; simp [maskToFinset, Nat.testBit_two_pow_sub_one]
  rw [huniv]
  symm
  refine Set.ncard_congr (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | _ u v => exact (mem_edgeSet _).mpr ((mem_edgeSet _).mp he)
  · intro e₁ e₂ _ _ heq
    induction e₁ using Sym2.ind with
    | _ a b =>
      induction e₂ using Sym2.ind with
      | _ c d =>
        simp only [Sym2.map_mk, Sym2.eq_iff] at heq ⊢
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
        · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      exact ⟨s(⟨x, mem_univ _⟩, ⟨y, mem_univ _⟩), (mem_edgeSet _).mp he, rfl⟩

private lemma compOfEdges_connected_of_dp {n : ℕ} (es : List (Fin n × Fin n))
    (hpos : 0 < dpConnCount n (compAdjBool n es)) :
    (compOfEdges n es).Connected := by
  rw [← connCount_eq_dpConnCount (compOfEdges n es) (compAdjBool n es) (compOfEdges_adj_iff n es),
    ← connCount_eq_connectingCount] at hpos
  unfold connCount at hpos
  obtain ⟨H, hHle, hHc⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hpos)
  exact hHc.mono hHle

private lemma not_half_of_comp_contains {n : ℕ} {G : SimpleGraph (Fin n)}
    (es : List (Fin n × Fin n)) (σ : Equiv.Perm (Fin n))
    (hmiss : ∀ e ∈ es, ¬ G.Adj (σ e.1) (σ e.2))
    (hlt : 2 * dpConnCount n (compAdjBool n es) <
      2 ^ edgeMaskCount n (compAdjBool n es) (2 ^ n - 1)) :
    ¬ IsHalfConnected G := by
  refine not_half_of_subgraph_iso (K := compOfEdges n es) σ ?_ ?_
  · intro u v huv
    refine ⟨fun heq => huv.ne (congrArg σ heq), fun hany => ?_⟩
    simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hany
    rcases hany with ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · rw [← h1, ← h2] at huv; exact hmiss e he huv
    · rw [← h1, ← h2] at huv; exact hmiss e he huv.symm
  · rw [connCount_eq_dpConnCount (compOfEdges n es) (compAdjBool n es) (compOfEdges_adj_iff n es),
      compOfEdges_edge_card]
    exact hlt

private lemma not_half_of_comp_embeds {n : ℕ} {G : SimpleGraph (Fin n)}
    (es : List (Fin n × Fin n)) (σ : Equiv.Perm (Fin n))
    (hembed : ∀ u v, u ≠ v → ¬ G.Adj (σ u) (σ v) →
      (es.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)) = true)
    (hgt : 2 ^ edgeMaskCount n (compAdjBool n es) (2 ^ n - 1) <
      2 * dpConnCount n (compAdjBool n es)) :
    ¬ IsHalfConnected G := by
  have hpos : 0 < dpConnCount n (compAdjBool n es) := by
    have := Nat.two_pow_pos (edgeMaskCount n (compAdjBool n es) (2 ^ n - 1))
    omega
  refine not_half_of_supergraph_iso (K := compOfEdges n es) σ ?_
    (compOfEdges_connected_of_dp es hpos) ?_
  · intro u v ⟨hne, hnot⟩
    by_contra hna
    exact hnot (hembed u v hne hna)
  · rw [connCount_eq_dpConnCount (compOfEdges n es) (compAdjBool n es) (compOfEdges_adj_iff n es),
      compOfEdges_edge_card]
    exact hgt

/-! #### Exact classification for `n = 2`, `n = 3`, `n = 4`, `n = 5` -/

/-- On `Fin 2`, `K_2` (`⊤`) is the unique half-connected graph. -/
theorem half_order_two_iff (G : SimpleGraph (Fin 2)) :
    IsHalfConnected G ↔ G = ⊤ := by
  constructor
  · intro hhalf
    have hconn := half_connected_is_connected hhalf
    ext u v
    simp only [top_adj]
    constructor
    · exact fun h => h.ne
    · intro hne
      obtain ⟨w, hw⟩ := exists_neighbor_of_connected (by omega) hconn u
      have hvw : v = w := by fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all
      exact hvw ▸ hw
  · rintro rfl
    have heq : (⊤ : SimpleGraph (Fin 2)) = compOfEdges 2 [] := by
      ext u v; simp [compOfEdges]
    unfold IsHalfConnected
    rw [heq, connCount_eq_dpConnCount _ _ (compOfEdges_adj_iff 2 []), compOfEdges_edge_card]
    decide

/-- On `Fin 3`, `K_3` (`⊤`) is the unique half-connected graph. -/
theorem half_order_three_iff (G : SimpleGraph (Fin 3)) :
    IsHalfConnected G ↔ G = ⊤ := by
  constructor
  · intro hhalf
    have hdeg := half_min_deg_ge_two (by omega) hhalf
    ext u v
    simp only [top_adj]
    constructor
    · exact fun h => h.ne
    · intro hne
      have hd := hdeg u
      have hsub : G.neighborFinset u ⊆ univ.erase u := by
        intro w hw; exact mem_erase.mpr ⟨((mem_neighborFinset G u w).mp hw).ne.symm, mem_univ _⟩
      have hcard : (G.neighborFinset u).card = (univ.erase u).card := by
        rw [card_neighborFinset_eq_degree, card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin]
        have hle := card_le_card hsub
        rw [card_neighborFinset_eq_degree, card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin] at hle
        omega
      have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
      exact (mem_neighborFinset G u v).mp (heq ▸ mem_erase.mpr ⟨hne.symm, mem_univ v⟩)
  · rintro rfl
    have heq : (⊤ : SimpleGraph (Fin 3)) = compOfEdges 3 [] := by
      ext u v; simp [compOfEdges]
    unfold IsHalfConnected
    rw [heq, connCount_eq_dpConnCount _ _ (compOfEdges_adj_iff 3 []), compOfEdges_edge_card]
    decide

private lemma exists_perm_of_pair {m : ℕ} {a b : Fin (m + 2)} (hab : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin (m + 2)), σ 0 = a ∧ σ 1 = b := by
  let σ₁ := Equiv.swap (0 : Fin (m + 2)) a
  let b' := σ₁.symm b
  have hb' : b' ≠ 0 := by
    intro h
    have := congrArg σ₁ h
    simp [b', σ₁] at this
    exact hab this.symm
  let σ₂ := Equiv.swap (1 : Fin (m + 2)) b'
  refine ⟨σ₂.trans σ₁, ?_, ?_⟩
  · change σ₁ (σ₂ 0) = a
    have h01 : (0 : Fin (m + 2)) ≠ 1 := by simp
    rw [Equiv.swap_apply_of_ne_of_ne h01 hb'.symm]
    simp [σ₁]
  · change σ₁ (σ₂ 1) = b
    simp [σ₂, b']

/-- No graph on `Fin 4` is half-connected. -/
theorem no_half_order_four (G : SimpleGraph (Fin 4)) : ¬ IsHalfConnected G := by
  by_cases htop : G = ⊤
  · subst htop
    refine not_half_of_comp_embeds (n := 4) [] (Equiv.refl _) ?_ (by decide)
    intro u v hne hna
    exact (hna hne).elim
  · have ⟨u, v, huv, hna⟩ : ∃ u v : Fin 4, u ≠ v ∧ ¬ G.Adj u v := by
      by_contra h
      push Not at h
      apply htop
      ext x y
      exact ⟨fun hxy => hxy.ne, fun hne => h x y hne⟩
    obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_of_pair huv
    refine not_half_of_comp_contains (n := 4) [(0, 1)] σ ?_ (by decide)
    intro e he
    simp only [List.mem_singleton] at he
    subst he
    simpa [hσ0, hσ1] using hna

private lemma fin_ofNat_ne {n a b : ℕ} [NeZero n] (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    (OfNat.ofNat a : Fin n) ≠ OfNat.ofNat b := by
  intro h
  have hv : a % n = b % n := congrArg Fin.val h
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
  exact hab hv

private lemma exists_perm_of_triple {m : ℕ} {a b c : Fin (m + 3)}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ σ : Equiv.Perm (Fin (m + 3)), σ 0 = a ∧ σ 1 = b ∧ σ 2 = c := by
  obtain ⟨σ₁, h0, h1⟩ := exists_perm_of_pair hab
  let c' := σ₁.symm c
  have hc0 : c' ≠ 0 := by
    intro h; have := congrArg σ₁ h; simp [c', h0] at this; exact hac this.symm
  have hc1 : c' ≠ 1 := by
    intro h; have := congrArg σ₁ h; simp [c', h1] at this; exact hbc this.symm
  let σ₂ := Equiv.swap (2 : Fin (m + 3)) c'
  refine ⟨σ₂.trans σ₁, ?_, ?_, ?_⟩
  · change σ₁ (σ₂ 0) = a
    have h02 : (0 : Fin (m + 3)) ≠ 2 := fin_ofNat_ne (a := 0) (b := 2) (by omega) (by omega) (by omega)
    rw [Equiv.swap_apply_of_ne_of_ne h02 hc0.symm, h0]
  · change σ₁ (σ₂ 1) = b
    have h12 : (1 : Fin (m + 3)) ≠ 2 := fin_ofNat_ne (a := 1) (b := 2) (by omega) (by omega) (by omega)
    rw [Equiv.swap_apply_of_ne_of_ne h12 hc1.symm, h1]
  · change σ₁ (σ₂ 2) = c
    simp [σ₂, c']

private lemma exists_perm_of_quad {m : ℕ} {a b c d : Fin (m + 4)}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ σ : Equiv.Perm (Fin (m + 4)), σ 0 = a ∧ σ 1 = b ∧ σ 2 = c ∧ σ 3 = d := by
  obtain ⟨σ₁, h0, h1, h2⟩ := exists_perm_of_triple hab hac hbc
  let d' := σ₁.symm d
  have hd0 : d' ≠ 0 := by
    intro h; have := congrArg σ₁ h; simp [d', h0] at this; exact had this.symm
  have hd1 : d' ≠ 1 := by
    intro h; have := congrArg σ₁ h; simp [d', h1] at this; exact hbd this.symm
  have hd2 : d' ≠ 2 := by
    intro h; have := congrArg σ₁ h; simp [d', h2] at this; exact hcd this.symm
  let σ₂ := Equiv.swap (3 : Fin (m + 4)) d'
  refine ⟨σ₂.trans σ₁, ?_, ?_, ?_, ?_⟩
  · change σ₁ (σ₂ 0) = a
    have h03 : (0 : Fin (m + 4)) ≠ 3 := fin_ofNat_ne (a := 0) (b := 3) (by omega) (by omega) (by omega)
    rw [Equiv.swap_apply_of_ne_of_ne h03 hd0.symm, h0]
  · change σ₁ (σ₂ 1) = b
    have h13 : (1 : Fin (m + 4)) ≠ 3 := fin_ofNat_ne (a := 1) (b := 3) (by omega) (by omega) (by omega)
    rw [Equiv.swap_apply_of_ne_of_ne h13 hd1.symm, h1]
  · change σ₁ (σ₂ 2) = c
    have h23 : (2 : Fin (m + 4)) ≠ 3 := fin_ofNat_ne (a := 2) (b := 3) (by omega) (by omega) (by omega)
    rw [Equiv.swap_apply_of_ne_of_ne h23 hd2.symm, h2]
  · change σ₁ (σ₂ 3) = d
    simp [σ₂, d']

/-- No graph on `Fin 5` is half-connected. -/
theorem no_half_order_five (G : SimpleGraph (Fin 5)) : ¬ IsHalfConnected G := by
  intro hhalf
  have hdeg2 := half_min_deg_ge_two (by omega) hhalf
  by_cases hlow : ∃ v : Fin 5, G.degree v = 2
  · obtain ⟨v, hv⟩ := hlow
    let miss := (univ.erase v) \ G.neighborFinset v
    have hcard : miss.card = 2 := by
      have hsub : G.neighborFinset v ⊆ univ.erase v := by
        intro w hw; exact mem_erase.mpr ⟨((mem_neighborFinset G v w).mp hw).ne.symm, mem_univ _⟩
      rw [card_sdiff_of_subset hsub, card_neighborFinset_eq_degree, hv,
        card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
    obtain ⟨a, b, hab, hmiss_eq⟩ := Finset.card_eq_two.mp hcard
    have ha : a ∈ miss := hmiss_eq ▸ mem_insert_self a {b}
    have hb : b ∈ miss := hmiss_eq ▸ mem_insert_of_mem (mem_singleton_self b)
    have hva : v ≠ a := (mem_erase.mp (mem_sdiff.mp ha).1).1.symm
    have hvb : v ≠ b := (mem_erase.mp (mem_sdiff.mp hb).1).1.symm
    have hna : ¬ G.Adj v a := fun h => (mem_sdiff.mp ha).2 ((mem_neighborFinset G v a).mpr h)
    have hnb : ¬ G.Adj v b := fun h => (mem_sdiff.mp hb).2 ((mem_neighborFinset G v b).mpr h)
    obtain ⟨σ, h0, h1, h2⟩ := exists_perm_of_triple hva hvb hab
    exact not_half_of_comp_contains (n := 5) [(0, 1), (0, 2)] σ (by
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · simpa [h0, h1] using hna
      · rw [List.mem_singleton.mp he']; simpa [h0, h2] using hnb) (by decide) hhalf
  · push Not at hlow
    have hdeg3 : ∀ v : Fin 5, 3 ≤ G.degree v := fun v => by
      have := hdeg2 v; have := hlow v; omega
    have hcomp_deg1 : ∀ v : Fin 5, ((univ.erase v) \ G.neighborFinset v).card ≤ 1 := by
      intro v
      have hsub : G.neighborFinset v ⊆ univ.erase v := by
        intro w hw; exact mem_erase.mpr ⟨((mem_neighborFinset G v w).mp hw).ne.symm, mem_univ _⟩
      rw [card_sdiff_of_subset hsub, card_neighborFinset_eq_degree, card_erase_of_mem (mem_univ v),
        card_univ, Fintype.card_fin]
      have := hdeg3 v; omega
    have huniq_miss : ∀ u v w : Fin 5, u ≠ v → u ≠ w → ¬ G.Adj u v → ¬ G.Adj u w → v = w := by
      intro u v w huv huw hna1 hna2
      let M := (univ.erase u) \ G.neighborFinset u
      have hvM : v ∈ M := mem_sdiff.mpr ⟨mem_erase.mpr ⟨huv.symm, mem_univ _⟩,
        fun h => hna1 ((mem_neighborFinset G u v).mp h)⟩
      have hwM : w ∈ M := mem_sdiff.mpr ⟨mem_erase.mpr ⟨huw.symm, mem_univ _⟩,
        fun h => hna2 ((mem_neighborFinset G u w).mp h)⟩
      exact Finset.card_le_one.mp (hcomp_deg1 u) v hvM w hwM
    by_cases he1 : ∃ a b : Fin 5, a ≠ b ∧ ¬ G.Adj a b
    · obtain ⟨a, b, hab, hnab⟩ := he1
      by_cases he2 : ∃ c d : Fin 5, c ≠ d ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ ¬ G.Adj c d
      · obtain ⟨c, d, hcd, hca, hcb, hda, hdb, hncd⟩ := he2
        obtain ⟨σ, h0, h1, h2, h3⟩ :=
          exists_perm_of_quad hab hca.symm hda.symm hcb.symm hdb.symm hcd
        refine not_half_of_comp_embeds (n := 5) [(0, 1), (2, 3)] σ ?_ (by decide) hhalf
        intro u v huv hna
        have hσne : σ u ≠ σ v := fun h => huv (σ.injective h)
        by_cases hu0 : u = 0
        · subst hu0
          have hv1 : σ v = b := huniq_miss a (σ v) b (h0 ▸ hσne) hab (h0 ▸ hna) hnab
          have : v = 1 := σ.injective (hv1.trans h1.symm)
          subst this; decide
        · by_cases hu1 : u = 1
          · subst hu1
            have hv0 : σ v = a := huniq_miss b (σ v) a (h1 ▸ hσne) hab.symm (h1 ▸ hna) (fun h => hnab h.symm)
            have : v = 0 := σ.injective (hv0.trans h0.symm)
            subst this; decide
          · by_cases hu2 : u = 2
            · subst hu2
              have hv3 : σ v = d := huniq_miss c (σ v) d (h2 ▸ hσne) hcd (h2 ▸ hna) hncd
              have : v = 3 := σ.injective (hv3.trans h3.symm)
              subst this; decide
            · by_cases hu3 : u = 3
              · subst hu3
                have hv2 : σ v = c := huniq_miss d (σ v) c (h3 ▸ hσne) hcd.symm (h3 ▸ hna) (fun h => hncd h.symm)
                have : v = 2 := σ.injective (hv2.trans h2.symm)
                subst this; decide
              · have hu4 : u = 4 := by fin_cases u <;> simp_all
                subst hu4
                exfalso
                by_cases hv0 : v = 0
                · subst hv0
                  have := huniq_miss a (σ 4) b (h0 ▸ hσne.symm) hab (h0 ▸ fun h => hna h.symm) hnab
                  exact absurd (σ.injective (this.trans h1.symm)) (by decide)
                · by_cases hv1 : v = 1
                  · subst hv1
                    have := huniq_miss b (σ 4) a (h1 ▸ hσne.symm) hab.symm (h1 ▸ fun h => hna h.symm) (fun h => hnab h.symm)
                    exact absurd (σ.injective (this.trans h0.symm)) (by decide)
                  · by_cases hv2 : v = 2
                    · subst hv2
                      have := huniq_miss c (σ 4) d (h2 ▸ hσne.symm) hcd (h2 ▸ fun h => hna h.symm) hncd
                      exact absurd (σ.injective (this.trans h3.symm)) (by decide)
                    · by_cases hv3 : v = 3
                      · subst hv3
                        have := huniq_miss d (σ 4) c (h3 ▸ hσne.symm) hcd.symm (h3 ▸ fun h => hna h.symm) (fun h => hncd h.symm)
                        exact absurd (σ.injective (this.trans h2.symm)) (by decide)
                      · exact huv (by fin_cases v <;> simp_all)
      · push Not at he2
        obtain ⟨σ, h0, h1⟩ := exists_perm_of_pair hab
        refine not_half_of_comp_embeds (n := 5) [(0, 1), (2, 3)] σ ?_ (by decide) hhalf
        intro u v huv hna
        have hσne : σ u ≠ σ v := fun h => huv (σ.injective h)
        by_cases hu0 : u = 0
        · subst hu0
          have hv1 : σ v = b := huniq_miss a (σ v) b (h0 ▸ hσne) hab (h0 ▸ hna) hnab
          have : v = 1 := σ.injective (hv1.trans h1.symm)
          subst this; decide
        · by_cases hu1 : u = 1
          · subst hu1
            have hv0 : σ v = a := huniq_miss b (σ v) a (h1 ▸ hσne) hab.symm (h1 ▸ hna) (fun h => hnab h.symm)
            have : v = 0 := σ.injective (hv0.trans h0.symm)
            subst this; decide
          · by_cases hv0 : v = 0
            · subst hv0
              have hu1' : σ u = b := huniq_miss a (σ u) b (h0 ▸ hσne.symm) hab (h0 ▸ fun h => hna h.symm) hnab
              exact (hu1 (σ.injective (hu1'.trans h1.symm))).elim
            · by_cases hv1 : v = 1
              · subst hv1
                have hu0' : σ u = a := huniq_miss b (σ u) a (h1 ▸ hσne.symm) hab.symm (h1 ▸ fun h => hna h.symm) (fun h => hnab h.symm)
                exact (hu0 (σ.injective (hu0'.trans h0.symm))).elim
              · exact (hna (he2 (σ u) (σ v) hσne
                  (fun h => hu0 (σ.injective (h.trans h0.symm)))
                  (fun h => hu1 (σ.injective (h.trans h1.symm)))
                  (fun h => hv0 (σ.injective (h.trans h0.symm)))
                  (fun h => hv1 (σ.injective (h.trans h1.symm))))).elim
    · push Not at he1
      refine not_half_of_comp_embeds (n := 5) [(0, 1), (2, 3)] (Equiv.refl _) ?_ (by decide) hhalf
      intro u v huv hna
      exact (hna (he1 u v huv)).elim

/-! #### Exact 12-extremal-graph classification for `n = 6` -/

private lemma exists_perm6_of_five {a b c d e : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    ∃ σ : Equiv.Perm (Fin 6),
      σ 0 = a ∧ σ 1 = b ∧ σ 2 = c ∧ σ 3 = d ∧ σ 4 = e := by
  obtain ⟨σ₁, h0, h1, h2, h3⟩ := exists_perm_of_quad hab hac had hbc hbd hcd
  let e' := σ₁.symm e
  have he0 : e' ≠ 0 := by intro h; have := congrArg σ₁ h; simp [e', h0] at this; exact hae this.symm
  have he1 : e' ≠ 1 := by intro h; have := congrArg σ₁ h; simp [e', h1] at this; exact hbe this.symm
  have he2 : e' ≠ 2 := by intro h; have := congrArg σ₁ h; simp [e', h2] at this; exact hce this.symm
  have he3 : e' ≠ 3 := by intro h; have := congrArg σ₁ h; simp [e', h3] at this; exact hde this.symm
  let σ₂ := Equiv.swap (4 : Fin 6) e'
  refine ⟨σ₂.trans σ₁, ?_, ?_, ?_, ?_, ?_⟩
  · change σ₁ (σ₂ 0) = a; rw [Equiv.swap_apply_of_ne_of_ne (by decide) he0.symm, h0]
  · change σ₁ (σ₂ 1) = b; rw [Equiv.swap_apply_of_ne_of_ne (by decide) he1.symm, h1]
  · change σ₁ (σ₂ 2) = c; rw [Equiv.swap_apply_of_ne_of_ne (by decide) he2.symm, h2]
  · change σ₁ (σ₂ 3) = d; rw [Equiv.swap_apply_of_ne_of_ne (by decide) he3.symm, h3]
  · change σ₁ (σ₂ 4) = e; simp [σ₂, e']

private lemma exists_perm6_of_six {a b c d e f : Fin 6}
    (hnd : [a, b, c, d, e, f].Nodup) :
    ∃ σ : Equiv.Perm (Fin 6),
      σ 0 = a ∧ σ 1 = b ∧ σ 2 = c ∧ σ 3 = d ∧ σ 4 = e ∧ σ 5 = f := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false, not_or, not_false_eq_true, and_true, ← ne_eq] at hnd
  obtain ⟨⟨hab, hac, had, hae, haf⟩, ⟨hbc, hbd, hbe, hbf⟩, ⟨hcd, hce, hcf⟩, ⟨hde, hdf⟩, hef⟩ := hnd
  obtain ⟨σ, h0, h1, h2, h3, h4⟩ := exists_perm6_of_five hab hac had hae hbc hbd hbe hcd hce hde
  refine ⟨σ, h0, h1, h2, h3, h4, ?_⟩
  have h5_ne : ∀ i : Fin 6, i ≠ 5 → σ 5 ≠ σ i := fun i hi h => hi (σ.injective h).symm
  have h5a : σ 5 ≠ a := h0 ▸ h5_ne 0 (by decide)
  have h5b : σ 5 ≠ b := h1 ▸ h5_ne 1 (by decide)
  have h5c : σ 5 ≠ c := h2 ▸ h5_ne 2 (by decide)
  have h5d : σ 5 ≠ d := h3 ▸ h5_ne 3 (by decide)
  have h5e : σ 5 ≠ e := h4 ▸ h5_ne 4 (by decide)
  have hS : ({a, b, c, d, e, f} : Finset (Fin 6)) = univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [card_insert_of_notMem (by simp [hab, hac, had, hae, haf]),
        card_insert_of_notMem (by simp [hbc, hbd, hbe, hbf]),
        card_insert_of_notMem (by simp [hcd, hce, hcf]),
        card_insert_of_notMem (by simp [hde, hdf]),
        card_insert_of_notMem (by simp [hef]),
        card_singleton, Fintype.card_fin]
  have hmem : σ 5 ∈ ({a, b, c, d, e, f} : Finset (Fin 6)) := hS.symm ▸ mem_univ _
  simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with h | h | h | h | h | h
  · exact (h5a h).elim
  · exact (h5b h).elim
  · exact (h5c h).elim
  · exact (h5d h).elim
  · exact (h5e h).elim
  · exact h

/-- Complement edge list of the 6 maximal `< 1/2` graphs and 6 minimal `> 1/2` graphs on `Fin 6`. -/
private def es6Paw     : List (Fin 6 × Fin 6) := [(0, 1), (0, 2), (0, 3), (1, 2)]
private def es6Chair   : List (Fin 6 × Fin 6) := [(0, 1), (0, 2), (0, 3), (1, 4)]
private def es6C5      : List (Fin 6 × Fin 6) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]
private def es6C4K2    : List (Fin 6 × Fin 6) := [(0, 1), (1, 2), (2, 3), (3, 0), (4, 5)]
private def es6P6      : List (Fin 6 × Fin 6) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]
private def es6C3P3    : List (Fin 6 × Fin 6) := [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5)]

private def es6StarK2  : List (Fin 6 × Fin 6) := [(0, 1), (0, 2), (0, 3), (4, 5)]
private def es6C4      : List (Fin 6 × Fin 6) := [(0, 1), (1, 2), (2, 3), (3, 0)]
private def es6P5      : List (Fin 6 × Fin 6) := [(0, 1), (1, 2), (2, 3), (3, 4)]
private def es6C3K2    : List (Fin 6 × Fin 6) := [(0, 1), (1, 2), (2, 0), (3, 4)]
private def es6P3P3    : List (Fin 6 × Fin 6) := [(0, 1), (1, 2), (3, 4), (4, 5)]
private def es6P4K2    : List (Fin 6 × Fin 6) := [(0, 1), (1, 2), (2, 3), (4, 5)]

-- Kernel-verified threshold inequalities on all 12 extremal graphs of order 6:
private lemma dp6_paw_lt :
    2 * dpConnCount 6 (compAdjBool 6 es6Paw) <
      2 ^ edgeMaskCount 6 (compAdjBool 6 es6Paw) (2 ^ 6 - 1) := by decide
private lemma dp6_chair_lt :
    2 * dpConnCount 6 (compAdjBool 6 es6Chair) <
      2 ^ edgeMaskCount 6 (compAdjBool 6 es6Chair) (2 ^ 6 - 1) := by decide
private lemma dp6_c5_lt :
    2 * dpConnCount 6 (compAdjBool 6 es6C5) <
      2 ^ edgeMaskCount 6 (compAdjBool 6 es6C5) (2 ^ 6 - 1) := by decide
private lemma dp6_c4k2_lt :
    2 * dpConnCount 6 (compAdjBool 6 es6C4K2) <
      2 ^ edgeMaskCount 6 (compAdjBool 6 es6C4K2) (2 ^ 6 - 1) := by decide
private lemma dp6_p6_lt :
    2 * dpConnCount 6 (compAdjBool 6 es6P6) <
      2 ^ edgeMaskCount 6 (compAdjBool 6 es6P6) (2 ^ 6 - 1) := by decide
private lemma dp6_c3p3_lt :
    2 * dpConnCount 6 (compAdjBool 6 es6C3P3) <
      2 ^ edgeMaskCount 6 (compAdjBool 6 es6C3P3) (2 ^ 6 - 1) := by decide

private lemma dp6_stark2_gt :
    2 ^ edgeMaskCount 6 (compAdjBool 6 es6StarK2) (2 ^ 6 - 1) <
      2 * dpConnCount 6 (compAdjBool 6 es6StarK2) := by decide
private lemma dp6_c4_gt :
    2 ^ edgeMaskCount 6 (compAdjBool 6 es6C4) (2 ^ 6 - 1) <
      2 * dpConnCount 6 (compAdjBool 6 es6C4) := by decide
private lemma dp6_p5_gt :
    2 ^ edgeMaskCount 6 (compAdjBool 6 es6P5) (2 ^ 6 - 1) <
      2 * dpConnCount 6 (compAdjBool 6 es6P5) := by decide
private lemma dp6_c3k2_gt :
    2 ^ edgeMaskCount 6 (compAdjBool 6 es6C3K2) (2 ^ 6 - 1) <
      2 * dpConnCount 6 (compAdjBool 6 es6C3K2) := by decide
private lemma dp6_p3p3_gt :
    2 ^ edgeMaskCount 6 (compAdjBool 6 es6P3P3) (2 ^ 6 - 1) <
      2 * dpConnCount 6 (compAdjBool 6 es6P3P3) := by decide
private lemma dp6_p4k2_gt :
    2 ^ edgeMaskCount 6 (compAdjBool 6 es6P4K2) (2 ^ 6 - 1) <
      2 * dpConnCount 6 (compAdjBool 6 es6P4K2) := by decide

private lemma fin6_cases_eq (u : Fin 6) :
    u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 := by
  fin_cases u <;> simp

private lemma degree_inst_eq {n : ℕ} (H : SimpleGraph (Fin n)) (v : Fin n)
    (i₁ i₂ : Fintype (H.neighborSet v)) :
    @SimpleGraph.degree (Fin n) H v i₁ = @SimpleGraph.degree (Fin n) H v i₂ := by
  cases Subsingleton.elim i₁ i₂; rfl

/-- Helper: every graph `H` on `Fin 6` with `Δ(H) ≤ 2` and `< 4` edges can add an edge
while keeping `Δ ≤ 2`. -/
private lemma extend_maxDeg_le_two_step (H : SimpleGraph (Fin 6))
    (hΔ : ∀ v, H.degree v ≤ 2) (he : H.edgeSet.ncard < 4) :
    ∃ H' : SimpleGraph (Fin 6), H ≤ H' ∧ (∀ v, H'.degree v ≤ 2) ∧
      H'.edgeSet.ncard = H.edgeSet.ncard + 1 := by
  let L := univ.filter (fun v : Fin 6 => H.degree v ≤ 1)
  have hsum : ∑ v : Fin 6, H.degree v = 2 * H.edgeSet.ncard := by
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges, Set.ncard_eq_toFinset_card']
    rfl
  have hLc_le : Lᶜ.card ≤ 3 := by
    have h2 : 2 * Lᶜ.card ≤ ∑ v ∈ Lᶜ, H.degree v := by
      calc
        2 * Lᶜ.card = ∑ _v ∈ Lᶜ, 2 := by simp [mul_comm]
        _ ≤ ∑ v ∈ Lᶜ, H.degree v := Finset.sum_le_sum fun v hv => by
          have hv' : ¬ H.degree v ≤ 1 := by simpa [L] using hv
          omega
    have hsub : ∑ v ∈ Lᶜ, H.degree v ≤ ∑ v : Fin 6, H.degree v :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    omega
  have hL_ge : 3 ≤ L.card := by
    have := Finset.card_add_card_compl L
    rw [Fintype.card_fin] at this
    omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < L.card)
  have hu1 : H.degree u ≤ 1 := (mem_filter.mp hu).2
  have hdiff : 0 < ((L.erase u) \ H.neighborFinset u).card := by
    have h1 := Finset.card_sdiff_add_card_inter (L.erase u) (H.neighborFinset u)
    have h2 : ((L.erase u) ∩ H.neighborFinset u).card ≤ (H.neighborFinset u).card :=
      card_le_card inter_subset_right
    rw [card_neighborFinset_eq_degree] at h2
    have h3 : (L.erase u).card = L.card - 1 := card_erase_of_mem hu
    omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hdiff
  obtain ⟨hvLu, hvN⟩ := mem_sdiff.mp hv
  obtain ⟨hvu, hvL⟩ := mem_erase.mp hvLu
  have hv1 : H.degree v ≤ 1 := (mem_filter.mp hvL).2
  have hna : ¬ H.Adj u v := fun h => hvN ((mem_neighborFinset H u v).mpr h)
  let H' : SimpleGraph (Fin 6) := H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  refine ⟨H', le_sup_left, ?_, ?_⟩
  · intro w
    have hsub : H'.neighborFinset w ⊆ H.neighborFinset w ∪ (if w = u then {v} else if w = v then {u} else ∅) := by
      intro z hz
      rcases (mem_neighborFinset H' w z).mp hz with hadj | hadj
      · exact mem_union_left _ ((mem_neighborFinset H w z).mpr hadj)
      · rw [fromEdgeSet_adj] at hadj
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hadj.1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact mem_union_right _ (by simp)
        · exact mem_union_right _ (by simp [hvu])
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hle
    have hdeg_le : H'.degree w ≤ 2 := by
      by_cases hwu : w = u
      · subst hwu; simp only [ite_true, card_singleton] at hle; omega
      · by_cases hwv : w = v
        · subst hwv; simp only [hwu, ite_false, ite_true, card_singleton] at hle; omega
        · simp only [hwu, hwv, ite_false, card_empty, add_zero] at hle
          exact hle.trans (hΔ w)
    rw [degree_inst_eq H' w _ _]
    exact hdeg_le
  · have hfe : (SimpleGraph.fromEdgeSet {s(u, v)}).edgeSet = {s(u, v)} := by
      rw [edgeSet_fromEdgeSet]
      ext e; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, by rw [h]; simpa [Sym2.mk_isDiag_iff] using hvu.symm⟩⟩
    rw [edgeSet_sup, hfe, Set.union_comm, Set.singleton_union,
      Set.ncard_insert_of_notMem (fun hm => hna ((mem_edgeSet H).mp hm))]

private lemma extend_maxDeg_le_two (H : SimpleGraph (Fin 6))
    (hΔ : ∀ v, H.degree v ≤ 2) (he : H.edgeSet.ncard ≤ 4) :
    ∃ H' : SimpleGraph (Fin 6), H ≤ H' ∧ (∀ v, H'.degree v ≤ 2) ∧ H'.edgeSet.ncard = 4 := by
  generalize hk : 4 - H.edgeSet.ncard = k
  induction k generalizing H with
  | zero => exact ⟨H, le_rfl, hΔ, by omega⟩
  | succ k ih =>
    obtain ⟨H₁, hle, hΔ₁, he₁⟩ := extend_maxDeg_le_two_step H hΔ (by omega)
    obtain ⟨H', hle', hΔ', he'⟩ := ih H₁ hΔ₁ (by omega) (by omega)
    exact ⟨H', hle.trans hle', hΔ', he'⟩

private lemma trim_edges_to_five (H : SimpleGraph (Fin 6))
    (hΔ : ∀ v, H.degree v ≤ 2) (he : 5 ≤ H.edgeSet.ncard) :
    ∃ H' : SimpleGraph (Fin 6), H' ≤ H ∧ (∀ v, H'.degree v ≤ 2) ∧ H'.edgeSet.ncard = 5 := by
  generalize hk : H.edgeSet.ncard - 5 = k
  induction k generalizing H with
  | zero => exact ⟨H, le_rfl, hΔ, by omega⟩
  | succ k ih =>
    have hpos : 0 < H.edgeSet.ncard := by omega
    obtain ⟨e, hemem⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hpos)
    let H₁ := H.deleteEdges {e}
    have hle : H₁ ≤ H := H.deleteEdges_le {e}
    have hΔ₁ : ∀ v, @SimpleGraph.degree (Fin 6) H₁ v
        (@Subtype.fintype _ _ (fun _ => Classical.propDecidable _) _) ≤ 2 := fun v => by
      have : H₁.neighborFinset v ⊆ H.neighborFinset v := fun w hw =>
        (mem_neighborFinset H v w).mpr (hle ((mem_neighborFinset H₁ v w).mp hw))
      have h1 : H₁.degree v ≤ 2 := by
        rw [← card_neighborFinset_eq_degree]
        exact (card_le_card this).trans (by rw [card_neighborFinset_eq_degree]; exact hΔ v)
      rwa [degree_inst_eq H₁ v _ _] at h1
    have he₁ : H₁.edgeSet.ncard = H.edgeSet.ncard - 1 := by
      have hcard := Set.ncard_insert_of_notMem (a := e) (s := H.edgeSet \ {e})
        (Set.notMem_sdiff_of_mem (Set.mem_singleton e))
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hemem] at hcard
      rw [edgeSet_deleteEdges]; omega
    obtain ⟨H', hle', hΔ', he'⟩ := ih H₁ hΔ₁ (by omega) (by omega)
    exact ⟨H', hle'.trans hle, hΔ', he'⟩

/-- Helper: extract the unique neighbor of a degree-1 vertex. -/
private lemma deg_one_neighbor {n : ℕ} {H : SimpleGraph (Fin n)} {v : Fin n} (hd : H.degree v = 1) :
    ∃ w : Fin n, H.neighborFinset v = {w} ∧ H.Adj v w := by
  rw [← card_neighborFinset_eq_degree] at hd
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hd
  exact ⟨w, hw, (mem_neighborFinset H v w).mp (hw ▸ mem_singleton_self w)⟩

/-- Helper: extract the two distinct neighbors of a degree-2 vertex. -/
private lemma deg_two_neighbors {n : ℕ} {H : SimpleGraph (Fin n)} {v : Fin n} (hd : H.degree v = 2) :
    ∃ a b : Fin n, a ≠ b ∧ H.neighborFinset v = {a, b} ∧ H.Adj v a ∧ H.Adj v b := by
  rw [← card_neighborFinset_eq_degree] at hd
  obtain ⟨a, b, hab, hne⟩ := Finset.card_eq_two.mp hd
  exact ⟨a, b, hab, hne,
    (mem_neighborFinset H v a).mp (hne ▸ mem_insert_self a {b}),
    (mem_neighborFinset H v b).mp (hne ▸ mem_insert_of_mem (mem_singleton_self b))⟩

/-- Helper: a 2-regular graph on a 3-element subset `S` is a triangle `C_3`. -/
private lemma two_reg_on_three {H : SimpleGraph (Fin 6)} {a b c : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : H.degree a = 2) (hb : H.degree b = 2) (_hc : H.degree c = 2)
    (hclosed : ∀ x ∈ ({a, b, c} : Finset (Fin 6)), ∀ y, H.Adj x y → y ∈ ({a, b, c} : Finset (Fin 6))) :
    H.Adj a b ∧ H.Adj b c ∧ H.Adj c a := by
  have hsub : ∀ x ∈ ({a, b, c} : Finset (Fin 6)),
      H.neighborFinset x ⊆ ({a, b, c} : Finset (Fin 6)).erase x := by
    intro x hx y hy
    have hxy := (mem_neighborFinset H x y).mp hy
    exact mem_erase.mpr ⟨hxy.ne.symm, hclosed x hx y hxy⟩
  have hcard_eq : ∀ x ∈ ({a, b, c} : Finset (Fin 6)), H.degree x = 2 →
      H.neighborFinset x = ({a, b, c} : Finset (Fin 6)).erase x := by
    intro x hx hdx
    refine Finset.eq_of_subset_of_card_le (hsub x hx) ?_
    rw [card_neighborFinset_eq_degree, hdx, card_erase_of_mem hx,
      card_insert_of_notMem (by simp [hab, hac]),
      card_insert_of_notMem (by simp [hbc]), card_singleton]
  have ha' := hcard_eq a (by simp) ha
  have hb' := hcard_eq b (by simp) hb
  refine ⟨(mem_neighborFinset H a b).mp (ha' ▸ by simp [hab.symm]),
          (mem_neighborFinset H b c).mp (hb' ▸ by simp [hbc.symm]),
          ((mem_neighborFinset H a c).mp (ha' ▸ by simp [hac.symm])).symm⟩

/-- Helper: a 2-regular graph on a 4-element subset `{a, b, c, d}` contains a 4-cycle
(and has no other edges on those 4 vertices). -/
private lemma two_reg_on_four {H : SimpleGraph (Fin 6)} {S : Finset (Fin 6)}
    (hScard : S.card = 4)
    (hdeg : ∀ x ∈ S, H.degree x = 2)
    (hclosed : ∀ x ∈ S, ∀ y, H.Adj x y → y ∈ S) :
    ∃ a b c d : Fin 6, [a, b, c, d].Nodup ∧ S = {a, b, c, d} ∧
      H.Adj a b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d a ∧ ¬ H.Adj a c ∧ ¬ H.Adj b d := by
  obtain ⟨a, haS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨b, d, hbd, haN, hab, had⟩ := deg_two_neighbors (hdeg a haS)
  have hbS : b ∈ S := hclosed a haS b hab
  have hdS : d ∈ S := hclosed a haS d had
  have hS_rem : (S \ {a, b, d}).card = 1 := by
    have hsub : ({a, b, d} : Finset (Fin 6)) ⊆ S := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    rw [card_sdiff_of_subset hsub, hScard,
      card_insert_of_notMem (by simp [hab.ne, had.ne]),
      card_insert_of_notMem (by simp [hbd]), card_singleton]
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hS_rem
  have hcS : c ∈ S := (mem_sdiff.mp (hc_eq ▸ mem_singleton_self c)).1
  have hcnot : c ∉ ({a, b, d} : Finset (Fin 6)) := (mem_sdiff.mp (hc_eq ▸ mem_singleton_self c)).2
  simp only [mem_insert, mem_singleton, not_or, ← ne_eq] at hcnot
  obtain ⟨hca, hcb, hcd⟩ := hcnot
  have hS_eq : S = {a, b, c, d} := by
    ext x
    constructor
    · intro hx
      by_cases hx3 : x ∈ ({a, b, d} : Finset (Fin 6))
      · simp only [mem_insert, mem_singleton] at hx3 ⊢
        rcases hx3 with rfl | rfl | rfl <;> simp
      · have : x ∈ S \ {a, b, d} := mem_sdiff.mpr ⟨hx, hx3⟩
        rw [hc_eq, mem_singleton] at this
        subst this; simp
    · intro hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hnac : ¬ H.Adj a c := by
    intro h
    have : c ∈ H.neighborFinset a := (mem_neighborFinset H a c).mpr h
    rw [haN] at this
    simp [hcb, hcd] at this
  have hcN_sub : H.neighborFinset c ⊆ {b, d} := by
    intro y hy
    have hcy := (mem_neighborFinset H c y).mp hy
    have hyS : y ∈ S := hclosed c hcS y hcy
    rw [hS_eq] at hyS
    simp only [mem_insert, mem_singleton] at hyS ⊢
    rcases hyS with rfl | rfl | rfl | rfl
    · exact (hnac hcy.symm).elim
    · exact Or.inl rfl
    · exact (hcy.ne rfl).elim
    · exact Or.inr rfl
  have hcN_eq : H.neighborFinset c = {b, d} := by
    refine Finset.eq_of_subset_of_card_le hcN_sub ?_
    rw [card_neighborFinset_eq_degree, hdeg c hcS, card_insert_of_notMem (by simp [hbd]), card_singleton]
  have hbc : H.Adj b c := ((mem_neighborFinset H c b).mp (hcN_eq ▸ mem_insert_self b {d})).symm
  have hcd_adj : H.Adj c d := (mem_neighborFinset H c d).mp (hcN_eq ▸ mem_insert_of_mem (mem_singleton_self d))
  have hbN_eq : H.neighborFinset b = {a, c} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      rcases mem_insert.mp hx with hxa | hx'
      · rw [hxa]; exact (mem_neighborFinset H b a).mpr hab.symm
      · rw [mem_singleton.mp hx']; exact (mem_neighborFinset H b c).mpr hbc
    · rw [card_neighborFinset_eq_degree, hdeg b hbS, card_insert_of_notMem (by simp [Ne.symm hca]), card_singleton]
  have hnbd : ¬ H.Adj b d := by
    intro h
    have : d ∈ H.neighborFinset b := (mem_neighborFinset H b d).mpr h
    rw [hbN_eq] at this
    simp [had.ne.symm, Ne.symm hcd] at this
  refine ⟨a, b, c, d, ?_, hS_eq, hab, hbc, hcd_adj, had.symm, hnac, hnbd⟩
  simp [hab.ne, Ne.symm hca, had.ne, Ne.symm hcb, hbd, hcd]

/-- Helper: there is no 2-regular graph on a 2-element closed subset. -/
private lemma no_two_reg_on_two {H : SimpleGraph (Fin 6)} {S : Finset (Fin 6)}
    (hScard : S.card = 2)
    (hdeg : ∀ x ∈ S, H.degree x = 2)
    (hclosed : ∀ x ∈ S, ∀ y, H.Adj x y → y ∈ S) : False := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hsub : H.neighborFinset a ⊆ S.erase a := by
    intro y hy
    have hay := (mem_neighborFinset H a y).mp hy
    exact mem_erase.mpr ⟨hay.ne.symm, hclosed a ha y hay⟩
  have hle := card_le_card hsub
  rw [card_neighborFinset_eq_degree, hdeg a ha, card_erase_of_mem ha, hScard] at hle
  omega

/-- Helper: there is no 2-regular graph on a 1-element closed subset. -/
private lemma no_two_reg_on_one {H : SimpleGraph (Fin 6)} {S : Finset (Fin 6)}
    (hScard : S.card = 1)
    (hdeg : ∀ x ∈ S, H.degree x = 2)
    (hclosed : ∀ x ∈ S, ∀ y, H.Adj x y → y ∈ S) : False := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hsub : H.neighborFinset a ⊆ S.erase a := by
    intro y hy
    have hay := (mem_neighborFinset H a y).mp hy
    exact mem_erase.mpr ⟨hay.ne.symm, hclosed a ha y hay⟩
  have hle := card_le_card hsub
  rw [card_neighborFinset_eq_degree, hdeg a ha, card_erase_of_mem ha, hScard] at hle
  omega

/-- Classify every `H` on `Fin 6` with `Δ(H) ≤ 2` and `|E(H)| = 4` as a subgraph of
one of the 5 `> 1/2` complement patterns (`C_4, P_5, C_3+K_2, P_3+P_3, P_4+K_2`). -/
private lemma classify_maxDeg2_edges4 (H : SimpleGraph (Fin 6))
    (hΔ : ∀ v, H.degree v ≤ 2) (he : H.edgeSet.ncard = 4) :
    (∃ σ : Equiv.Perm (Fin 6), ∀ u v, H.Adj (σ u) (σ v) →
      (es6C4.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)) = true) ∨
    (∃ σ : Equiv.Perm (Fin 6), ∀ u v, H.Adj (σ u) (σ v) →
      (es6P5.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)) = true) ∨
    (∃ σ : Equiv.Perm (Fin 6), ∀ u v, H.Adj (σ u) (σ v) →
      (es6C3K2.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)) = true) ∨
    (∃ σ : Equiv.Perm (Fin 6), ∀ u v, H.Adj (σ u) (σ v) →
      (es6P3P3.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)) = true) ∨
    (∃ σ : Equiv.Perm (Fin 6), ∀ u v, H.Adj (σ u) (σ v) →
      (es6P4K2.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)) = true) := by
  let D2 := univ.filter (fun v : Fin 6 => H.degree v = 2)
  let D1 := univ.filter (fun v : Fin 6 => H.degree v = 1)
  let D0 := univ.filter (fun v : Fin 6 => H.degree v = 0)
  have hsum : 2 * D2.card + D1.card = 8 := by
    have hdeg_sum : ∑ v : Fin 6, H.degree v = 8 := by
      rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
      have hcard : H.edgeFinset.card = 4 := by
        change H.edgeSet.toFinset.card = 4
        rw [← Set.ncard_eq_toFinset_card']; exact he
      omega
    have hdecomp : ∑ v : Fin 6, H.degree v = 2 * D2.card + D1.card := by
      have hpt : ∀ v : Fin 6, H.degree v = (if H.degree v = 2 then 2 else 0) + (if H.degree v = 1 then 1 else 0) := by
        intro v
        by_cases h2' : H.degree v = 2
        · simp [h2']
        · by_cases h1' : H.degree v = 1
          · simp [h1']
          · have := hΔ v
            have h0' : H.degree v = 0 := by omega
            simp [h0']
      calc
        ∑ v : Fin 6, H.degree v
            = ∑ v : Fin 6, ((if H.degree v = 2 then 2 else 0) + (if H.degree v = 1 then 1 else 0)) :=
              Finset.sum_congr rfl fun v _ => hpt v
        _ = (∑ v : Fin 6, if H.degree v = 2 then 2 else 0) + (∑ v : Fin 6, if H.degree v = 1 then 1 else 0) :=
              Finset.sum_add_distrib
        _ = 2 * D2.card + D1.card := by
              rw [Finset.sum_ite, Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const_zero,
                add_zero, add_zero, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
              simp only [D2, D1]; ring
    omega
  have htot : D2.card + D1.card + D0.card = 6 := by
    have hdisj12 : Disjoint D2 D1 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
    have hdisj120 : Disjoint (D2 ∪ D1) D0 := Finset.disjoint_left.mpr fun v hv1 hv0 => by
      have h0 := (mem_filter.mp hv0).2
      rcases mem_union.mp hv1 with h | h <;> (have := (mem_filter.mp h).2; omega)
    have hunion : D2 ∪ D1 ∪ D0 = univ := by
      ext v; simp only [D2, D1, D0, mem_union, mem_filter, mem_univ, true_and, iff_true]
      have := hΔ v; omega
    have := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdisj120, card_union_of_disjoint hdisj12, card_univ, Fintype.card_fin] at this
    exact this
  have hcases : (D2.card = 4 ∧ D1.card = 0) ∨ (D2.card = 3 ∧ D1.card = 2) ∨ (D2.card = 2 ∧ D1.card = 4) := by
    omega
  have hdeg0_no : ∀ x y : Fin 6, H.degree x = 0 → ¬ H.Adj x y := fun x y hx hxy => by
    have : 0 < (H.neighborFinset x).card := card_pos.mpr ⟨y, (mem_neighborFinset H x y).mpr hxy⟩
    rw [card_neighborFinset_eq_degree] at this; omega
  rcases hcases with ⟨h2, h1⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩
  · -- Case (2,2,2,2,0,0): C_4
    left
    have hclosed : ∀ x ∈ D2, ∀ y, H.Adj x y → y ∈ D2 := by
      intro x _ y hxy
      have hy0 : H.degree y ≠ 0 := fun h0 => hdeg0_no y x h0 hxy.symm
      have hy1 : H.degree y ≠ 1 := fun h1' => by
        have hyD1 : y ∈ D1 := mem_filter.mpr ⟨mem_univ _, h1'⟩
        have := card_pos.mpr ⟨y, hyD1⟩; omega
      have := hΔ y
      exact mem_filter.mpr ⟨mem_univ _, by omega⟩
    obtain ⟨a, b, c, d, hnd, hD2eq, hab, hbc, hcd, hda, hnac, hnbd⟩ :=
      two_reg_on_four h2 (fun x hx => (mem_filter.mp hx).2) hclosed
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false, not_or, not_false_eq_true, and_true, ← ne_eq] at hnd
    obtain ⟨⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩ := hnd
    obtain ⟨σ, hσ0, hσ1, hσ2, hσ3⟩ := exists_perm_of_quad h12 h13 h14 h23 h24 h34
    refine ⟨σ, fun u v huv => ?_⟩
    have huD : σ u ∈ D2 := by
      by_contra h
      have h0 : H.degree (σ u) = 0 := by
        have := hΔ (σ u)
        have h1' : H.degree (σ u) ≠ 1 := fun hc => by
          have huD1 : σ u ∈ D1 := mem_filter.mpr ⟨mem_univ _, hc⟩
          have := card_pos.mpr ⟨σ u, huD1⟩; omega
        have h2' : H.degree (σ u) ≠ 2 := fun hc => h (mem_filter.mpr ⟨mem_univ _, hc⟩)
        omega
      exact hdeg0_no _ _ h0 huv
    have hvD : σ v ∈ D2 := hclosed _ huD _ huv
    have hu4 : u.1 < 4 := by
      rw [hD2eq] at huD
      simp only [mem_insert, mem_singleton] at huD
      rcases huD with h | h | h | h
      · rw [σ.injective (h.trans hσ0.symm)]; omega
      · rw [σ.injective (h.trans hσ1.symm)]; omega
      · rw [σ.injective (h.trans hσ2.symm)]; omega
      · rw [σ.injective (h.trans hσ3.symm)]; omega
    have hv4 : v.1 < 4 := by
      rw [hD2eq] at hvD
      simp only [mem_insert, mem_singleton] at hvD
      rcases hvD with h | h | h | h
      · rw [σ.injective (h.trans hσ0.symm)]; omega
      · rw [σ.injective (h.trans hσ1.symm)]; omega
      · rw [σ.injective (h.trans hσ2.symm)]; omega
      · rw [σ.injective (h.trans hσ3.symm)]; omega
    rcases fin6_cases_eq u with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases fin6_cases_eq v with rfl | rfl | rfl | rfl | rfl | rfl <;> try omega
    all_goals try exact (huv.ne rfl).elim
    all_goals try decide
    · rw [hσ0, hσ2] at huv; exact (hnac huv).elim
    · rw [hσ1, hσ3] at huv; exact (hnbd huv).elim
    · rw [hσ2, hσ0] at huv; exact (hnac huv.symm).elim
    · rw [hσ3, hσ1] at huv; exact (hnbd huv.symm).elim
  · -- Case (2,2,2,1,1,0): C_3 + K_2 or P_5
    obtain ⟨x, y, hxy_ne, hD1eq⟩ := Finset.card_eq_two.mp h1
    have hxD1 : x ∈ D1 := hD1eq ▸ mem_insert_self x {y}
    have hyD1 : y ∈ D1 := hD1eq ▸ mem_insert_of_mem (mem_singleton_self y)
    have hx1 : H.degree x = 1 := (mem_filter.mp hxD1).2
    have hy1 : H.degree y = 1 := (mem_filter.mp hyD1).2
    have hD0_one : D0.card = 1 := by omega
    obtain ⟨z, hD0eq⟩ := Finset.card_eq_one.mp hD0_one
    have hzD0 : z ∈ D0 := hD0eq ▸ mem_singleton_self z
    have hz0 : H.degree z = 0 := (mem_filter.mp hzD0).2
    by_cases hxy : H.Adj x y
    · -- C_3 + K_2
      right; right; left
      obtain ⟨a, haD2⟩ := Finset.card_pos.mp (by omega : 0 < D2.card)
      obtain ⟨b, c, hbc, haN, hab, hac⟩ := deg_two_neighbors ((mem_filter.mp haD2).2)
      have hxN : H.neighborFinset x = {y} := by
        obtain ⟨w, hw, _⟩ := deg_one_neighbor hx1
        have : y ∈ H.neighborFinset x := (mem_neighborFinset H x y).mpr hxy
        rw [hw, mem_singleton] at this; subst this; exact hw
      have hyN : H.neighborFinset y = {x} := by
        obtain ⟨w, hw, _⟩ := deg_one_neighbor hy1
        have : x ∈ H.neighborFinset y := (mem_neighborFinset H y x).mpr hxy.symm
        rw [hw, mem_singleton] at this; subst this; exact hw
      have hD2_closed : ∀ u ∈ D2, ∀ v, H.Adj u v → v ∈ D2 := by
        intro u hu v huv
        have hu2 := (mem_filter.mp hu).2
        have hv0 : H.degree v ≠ 0 := fun h => hdeg0_no v u h huv.symm
        have hv1 : H.degree v ≠ 1 := fun h => by
          have hvD1 : v ∈ D1 := mem_filter.mpr ⟨mem_univ _, h⟩
          rw [hD1eq] at hvD1
          rcases mem_insert.mp hvD1 with hvx | h'
          · rw [hvx] at huv
            have : u ∈ H.neighborFinset x := (mem_neighborFinset H x u).mpr huv.symm
            rw [hxN, mem_singleton] at this; subst this; omega
          · rw [mem_singleton.mp h'] at huv
            have : u ∈ H.neighborFinset y := (mem_neighborFinset H y u).mpr huv.symm
            rw [hyN, mem_singleton] at this; subst this; omega
        have := hΔ v
        exact mem_filter.mpr ⟨mem_univ _, by omega⟩
      have hbD2 : b ∈ D2 := hD2_closed a haD2 b hab
      have hcD2 : c ∈ D2 := hD2_closed a haD2 c hac
      have hD2eq : D2 = {a, b, c} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro u hu; simp only [mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl | rfl <;> assumption
        · rw [h2, card_insert_of_notMem (by simp [hab.ne, hac.ne]),
            card_insert_of_notMem (by simp [hbc]), card_singleton]
      have hne_all : [a, b, c, x, y, z].Nodup := by
        have ha2 := (mem_filter.mp haD2).2
        have hb2 := (mem_filter.mp hbD2).2
        have hc2 := (mem_filter.mp hcD2).2
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false, not_or, not_false_eq_true, and_true, ← ne_eq]
        refine ⟨⟨hab.ne, hac.ne, fun h => by rw [h] at ha2; omega,
                 fun h => by rw [h] at ha2; omega, fun h => by rw [h] at ha2; omega⟩,
                ⟨hbc, fun h => by rw [h] at hb2; omega,
                 fun h => by rw [h] at hb2; omega, fun h => by rw [h] at hb2; omega⟩,
                ⟨fun h => by rw [h] at hc2; omega,
                 fun h => by rw [h] at hc2; omega, fun h => by rw [h] at hc2; omega⟩,
                ⟨hxy_ne, fun h => by rw [h] at hx1; omega⟩,
                fun h => by rw [h] at hy1; omega⟩
      obtain ⟨σ, h0, h1, h2', h3, h4, h5⟩ := exists_perm6_of_six hne_all
      refine ⟨σ, fun u v huv => ?_⟩
      rcases fin6_cases_eq u with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases fin6_cases_eq v with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try exact (huv.ne rfl).elim
      all_goals try decide
      all_goals (
        try (rw [h5] at huv; exact (hdeg0_no _ _ hz0 huv).elim)
        try (rw [h5] at huv; exact (hdeg0_no _ _ hz0 huv.symm).elim)
        try (rw [h3] at huv; have h := (mem_neighborFinset H x _).mpr huv; rw [hxN, mem_singleton] at h; exact absurd (σ.injective (h.trans h4.symm)) (by decide))
        try (rw [h3] at huv; have h := (mem_neighborFinset H x _).mpr huv.symm; rw [hxN, mem_singleton] at h; exact absurd (σ.injective (h.trans h4.symm)) (by decide))
        try (rw [h4] at huv; have h := (mem_neighborFinset H y _).mpr huv; rw [hyN, mem_singleton] at h; exact absurd (σ.injective (h.trans h3.symm)) (by decide))
        try (rw [h4] at huv; have h := (mem_neighborFinset H y _).mpr huv.symm; rw [hyN, mem_singleton] at h; exact absurd (σ.injective (h.trans h3.symm)) (by decide)))
    · -- P_5: x - a - c - b - y
      right; left
      obtain ⟨a, hxN, hxa⟩ := deg_one_neighbor hx1
      obtain ⟨b, hyN, hyb⟩ := deg_one_neighbor hy1
      have haD2 : a ∈ D2 := by
        have ha0 : H.degree a ≠ 0 := fun h => hdeg0_no a x h hxa.symm
        have ha1 : H.degree a ≠ 1 := fun h => by
          have haD1 : a ∈ D1 := mem_filter.mpr ⟨mem_univ _, h⟩
          rw [hD1eq] at haD1
          rcases mem_insert.mp haD1 with rfl | h'
          · exact hxa.ne rfl
          · rw [mem_singleton.mp h'] at hxa; exact hxy hxa
        exact mem_filter.mpr ⟨mem_univ _, by have := hΔ a; omega⟩
      have hbD2 : b ∈ D2 := by
        have hb0 : H.degree b ≠ 0 := fun h => hdeg0_no b y h hyb.symm
        have hb1 : H.degree b ≠ 1 := fun h => by
          have hbD1 : b ∈ D1 := mem_filter.mpr ⟨mem_univ _, h⟩
          rw [hD1eq] at hbD1
          rcases mem_insert.mp hbD1 with rfl | h'
          · exact hxy hyb.symm
          · rw [mem_singleton.mp h'] at hyb; exact hyb.ne rfl
        exact mem_filter.mpr ⟨mem_univ _, by have := hΔ b; omega⟩
      have hab_ne : a ≠ b := by
        intro hab; subst hab
        have haN : H.neighborFinset a = {x, y} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro w hw; rcases mem_insert.mp hw with hwx | hw'
            · rw [hwx]; exact (mem_neighborFinset H a x).mpr hxa.symm
            · rw [mem_singleton.mp hw']; exact (mem_neighborFinset H a y).mpr hyb.symm
          · rw [card_neighborFinset_eq_degree, (mem_filter.mp haD2).2,
              card_insert_of_notMem (by simp [hxy_ne]), card_singleton]
        refine no_two_reg_on_two (H := H) (S := D2.erase a)
          (by rw [card_erase_of_mem haD2, h2])
          (fun u hu => (mem_filter.mp (mem_erase.mp hu).2).2) ?_
        intro u hu v huv
        obtain ⟨hua, huD2⟩ := mem_erase.mp hu
        have hv0 : H.degree v ≠ 0 := fun h => hdeg0_no v u h huv.symm
        have hv1 : H.degree v ≠ 1 := fun h => by
          have hvD1 : v ∈ D1 := mem_filter.mpr ⟨mem_univ _, h⟩
          rw [hD1eq] at hvD1
          rcases mem_insert.mp hvD1 with hvx | h'
          · rw [hvx] at huv
            have : u ∈ H.neighborFinset x := (mem_neighborFinset H x u).mpr huv.symm
            rw [hxN, mem_singleton] at this; exact hua this
          · rw [mem_singleton.mp h'] at huv
            have : u ∈ H.neighborFinset y := (mem_neighborFinset H y u).mpr huv.symm
            rw [hyN, mem_singleton] at this; exact hua this
        have hvn : v ≠ a := fun h => by
          rw [h] at huv
          have : u ∈ H.neighborFinset a := (mem_neighborFinset H a u).mpr huv.symm
          rw [haN] at this
          have hu2 := (mem_filter.mp huD2).2
          simp only [mem_insert, mem_singleton] at this
          rcases this with rfl | rfl <;> omega
        exact mem_erase.mpr ⟨hvn, mem_filter.mpr ⟨mem_univ _, by have := hΔ v; omega⟩⟩
      have hrem1 : (D2 \ {a, b}).card = 1 := by
        have hsub : ({a, b} : Finset (Fin 6)) ⊆ D2 := by
          intro w hw; rcases mem_insert.mp hw with rfl | hw'
          · exact haD2
          · rw [mem_singleton.mp hw']; exact hbD2
        rw [card_sdiff_of_subset hsub, h2, card_insert_of_notMem (by simp [hab_ne]), card_singleton]
      obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hrem1
      have hcD2 : c ∈ D2 := (mem_sdiff.mp (hc_eq ▸ mem_singleton_self c)).1
      have hcnot : c ∉ ({a, b} : Finset (Fin 6)) := (mem_sdiff.mp (hc_eq ▸ mem_singleton_self c)).2
      simp only [mem_insert, mem_singleton, not_or, ← ne_eq] at hcnot
      obtain ⟨hca, hcb⟩ := hcnot
      have hD2eq : D2 = {a, b, c} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro u hu; simp only [mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl | rfl <;> assumption
        · rw [h2, card_insert_of_notMem (by simp [hab_ne, hca.symm]),
            card_insert_of_notMem (by simp [hcb.symm]), card_singleton]
      have hcN_sub : H.neighborFinset c ⊆ {a, b} := by
        intro v hv
        have hcv := (mem_neighborFinset H c v).mp hv
        have hv0 : H.degree v ≠ 0 := fun h => hdeg0_no v c h hcv.symm
        have hv1 : H.degree v ≠ 1 := fun h => by
          have hvD1 : v ∈ D1 := mem_filter.mpr ⟨mem_univ _, h⟩
          rw [hD1eq] at hvD1
          rcases mem_insert.mp hvD1 with hvx | h'
          · rw [hvx] at hcv
            have : c ∈ H.neighborFinset x := (mem_neighborFinset H x c).mpr hcv.symm
            rw [hxN, mem_singleton] at this; exact hca this
          · rw [mem_singleton.mp h'] at hcv
            have : c ∈ H.neighborFinset y := (mem_neighborFinset H y c).mpr hcv.symm
            rw [hyN, mem_singleton] at this; exact hcb this
        have hvD2 : v ∈ D2 := mem_filter.mpr ⟨mem_univ _, by have := hΔ v; omega⟩
        rw [hD2eq] at hvD2
        simp only [mem_insert, mem_singleton] at hvD2 ⊢
        rcases hvD2 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hcv.ne rfl).elim
      have hcN : H.neighborFinset c = {a, b} := by
        refine Finset.eq_of_subset_of_card_le hcN_sub ?_
        rw [card_neighborFinset_eq_degree, (mem_filter.mp hcD2).2,
          card_insert_of_notMem (by simp [hab_ne]), card_singleton]
      have hac : H.Adj a c := ((mem_neighborFinset H c a).mp (hcN ▸ mem_insert_self a {b})).symm
      have hcb_adj : H.Adj c b := (mem_neighborFinset H c b).mp (hcN ▸ mem_insert_of_mem (mem_singleton_self b))
      have haN : H.neighborFinset a = {x, c} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro w hw; rcases mem_insert.mp hw with hwx | hw'
          · rw [hwx]; exact (mem_neighborFinset H a x).mpr hxa.symm
          · rw [mem_singleton.mp hw']; exact (mem_neighborFinset H a c).mpr hac
        · rw [card_neighborFinset_eq_degree, (mem_filter.mp haD2).2,
            card_insert_of_notMem (by simp; intro h; rw [h] at hx1; have := (mem_filter.mp hcD2).2; omega),
            card_singleton]
      have hbN : H.neighborFinset b = {c, y} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro w hw; rcases mem_insert.mp hw with hwc | hw'
          · rw [hwc]; exact (mem_neighborFinset H b c).mpr hcb_adj.symm
          · rw [mem_singleton.mp hw']; exact (mem_neighborFinset H b y).mpr hyb.symm
        · rw [card_neighborFinset_eq_degree, (mem_filter.mp hbD2).2,
            card_insert_of_notMem (by simp; intro h; rw [h] at hcD2; have := (mem_filter.mp hcD2).2; omega),
            card_singleton]
      have hne_all : [x, a, c, b, y, z].Nodup := by
        have ha2 := (mem_filter.mp haD2).2
        have hb2 := (mem_filter.mp hbD2).2
        have hc2 := (mem_filter.mp hcD2).2
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false, not_or, not_false_eq_true, and_true, ← ne_eq]
        refine ⟨⟨fun h => by rw [h] at hx1; omega, fun h => by rw [h] at hx1; omega,
                 fun h => by rw [h] at hx1; omega, hxy_ne, fun h => by rw [h] at hx1; omega⟩,
                ⟨hca.symm, hab_ne, fun h => by rw [h] at ha2; omega, fun h => by rw [h] at ha2; omega⟩,
                ⟨hcb, fun h => by rw [h] at hc2; omega, fun h => by rw [h] at hc2; omega⟩,
                ⟨fun h => by rw [h] at hb2; omega, fun h => by rw [h] at hb2; omega⟩,
                fun h => by rw [h] at hy1; omega⟩
      obtain ⟨σ, h0, h1, h2', h3, h4, h5⟩ := exists_perm6_of_six hne_all
      refine ⟨σ, fun u v huv => ?_⟩
      rcases fin6_cases_eq u with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases fin6_cases_eq v with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try exact (huv.ne rfl).elim
      all_goals try decide
      all_goals (
        try (rw [h5] at huv; exact (hdeg0_no _ _ hz0 huv).elim)
        try (rw [h5] at huv; exact (hdeg0_no _ _ hz0 huv.symm).elim)
        try (rw [h0] at huv; have h := (mem_neighborFinset H x _).mpr huv; rw [hxN, mem_singleton] at h; exact absurd (σ.injective (h.trans h1.symm)) (by decide))
        try (rw [h0] at huv; have h := (mem_neighborFinset H x _).mpr huv.symm; rw [hxN, mem_singleton] at h; exact absurd (σ.injective (h.trans h1.symm)) (by decide))
        try (rw [h4] at huv; have h := (mem_neighborFinset H y _).mpr huv; rw [hyN, mem_singleton] at h; exact absurd (σ.injective (h.trans h3.symm)) (by decide))
        try (rw [h4] at huv; have h := (mem_neighborFinset H y _).mpr huv.symm; rw [hyN, mem_singleton] at h; exact absurd (σ.injective (h.trans h3.symm)) (by decide))
        try (rw [h1, h3] at huv; have h := (mem_neighborFinset H a b).mpr huv; rw [haN] at h; rcases mem_insert.mp h with hbx | hbc; exact absurd (σ.injective (h3.trans (hbx.trans h0.symm))) (by decide); exact absurd (σ.injective (h3.trans ((mem_singleton.mp hbc).trans h2'.symm))) (by decide))
        try (rw [h3, h1] at huv; have h := (mem_neighborFinset H a b).mpr huv.symm; rw [haN] at h; rcases mem_insert.mp h with hbx | hbc; exact absurd (σ.injective (h3.trans (hbx.trans h0.symm))) (by decide); exact absurd (σ.injective (h3.trans ((mem_singleton.mp hbc).trans h2'.symm))) (by decide)))
  · -- Case (2,2,1,1,1,1): P_4 + K_2 or P_3 + P_3
    obtain ⟨a, b, hab_ne, hD2eq⟩ := Finset.card_eq_two.mp h2
    have haD2 : a ∈ D2 := hD2eq ▸ mem_insert_self a {b}
    have hbD2 : b ∈ D2 := hD2eq ▸ mem_insert_of_mem (mem_singleton_self b)
    have ha2 : H.degree a = 2 := (mem_filter.mp haD2).2
    have hb2 : H.degree b = 2 := (mem_filter.mp hbD2).2
    have hD1_of : ∀ v : Fin 6, v ≠ a → v ≠ b → H.degree v = 1 := by
      intro v hva hvb
      have hv0 : H.degree v ≠ 0 := fun h => by
        have hvD0 : v ∈ D0 := mem_filter.mpr ⟨mem_univ _, h⟩
        have := card_pos.mpr ⟨v, hvD0⟩; omega
      have hv2 : H.degree v ≠ 2 := fun h => by
        have : v ∈ D2 := mem_filter.mpr ⟨mem_univ _, h⟩
        rw [hD2eq] at this; simp [hva, hvb] at this
      have := hΔ v; omega
    by_cases hab : H.Adj a b
    · -- P_4 + K_2: x - a - b - y and p - q
      right; right; right; right
      have ha_rem : (H.neighborFinset a \ {b}).card = 1 := by
        have hbN : b ∈ H.neighborFinset a := (mem_neighborFinset H a b).mpr hab
        rw [card_sdiff_of_subset (singleton_subset_iff.mpr hbN), card_neighborFinset_eq_degree, ha2, card_singleton]
      obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp ha_rem
      have hax : H.Adj a x := (mem_neighborFinset H a x).mp (mem_sdiff.mp (hx_eq ▸ mem_singleton_self x)).1
      have hxb : x ≠ b := fun h => (mem_sdiff.mp (hx_eq ▸ mem_singleton_self x)).2 (mem_singleton.mpr h)
      have hx1 : H.degree x = 1 := hD1_of x hax.ne.symm hxb
      have hxN : H.neighborFinset x = {a} := by
        obtain ⟨w, hw, _⟩ := deg_one_neighbor hx1
        have : a ∈ H.neighborFinset x := (mem_neighborFinset H x a).mpr hax.symm
        rw [hw, mem_singleton] at this; subst this; exact hw
      have hb_rem : (H.neighborFinset b \ {a}).card = 1 := by
        have haN' : a ∈ H.neighborFinset b := (mem_neighborFinset H b a).mpr hab.symm
        rw [card_sdiff_of_subset (singleton_subset_iff.mpr haN'), card_neighborFinset_eq_degree, hb2, card_singleton]
      obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hb_rem
      have hby : H.Adj b y := (mem_neighborFinset H b y).mp (mem_sdiff.mp (hy_eq ▸ mem_singleton_self y)).1
      have hya : y ≠ a := fun h => (mem_sdiff.mp (hy_eq ▸ mem_singleton_self y)).2 (mem_singleton.mpr h)
      have hxy : x ≠ y := by
        intro h; subst h
        have : b ∈ H.neighborFinset x := (mem_neighborFinset H x b).mpr hby.symm
        rw [hxN, mem_singleton] at this; exact hab_ne this.symm
      have hy1 : H.degree y = 1 := hD1_of y hya hby.ne.symm
      have hyN : H.neighborFinset y = {b} := by
        obtain ⟨w, hw, _⟩ := deg_one_neighbor hy1
        have : b ∈ H.neighborFinset y := (mem_neighborFinset H y b).mpr hby.symm
        rw [hw, mem_singleton] at this; subst this; exact hw
      have haN : H.neighborFinset a = {x, b} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro w hw; rcases mem_insert.mp hw with hwx | hw'
          · rw [hwx]; exact (mem_neighborFinset H a x).mpr hax
          · rw [mem_singleton.mp hw']; exact (mem_neighborFinset H a b).mpr hab
        · rw [card_neighborFinset_eq_degree, ha2, card_insert_of_notMem (by simp [hxb]), card_singleton]
      have hbN : H.neighborFinset b = {a, y} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro w hw; rcases mem_insert.mp hw with hwa | hw'
          · rw [hwa]; exact (mem_neighborFinset H b a).mpr hab.symm
          · rw [mem_singleton.mp hw']; exact (mem_neighborFinset H b y).mpr hby
        · rw [card_neighborFinset_eq_degree, hb2, card_insert_of_notMem (by simp [hya.symm]), card_singleton]
      have hrem2 : (univ \ ({x, a, b, y} : Finset (Fin 6))).card = 2 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
          card_insert_of_notMem (by simp [hax.ne.symm, hxb, hxy]),
          card_insert_of_notMem (by simp [hab_ne, hya.symm]),
          card_insert_of_notMem (by simp [hby.ne]), card_singleton]
      obtain ⟨p, q, hpq, hpq_eq⟩ := Finset.card_eq_two.mp hrem2
      have hp_not : p ∉ ({x, a, b, y} : Finset (Fin 6)) := (mem_sdiff.mp (hpq_eq ▸ mem_insert_self p {q})).2
      have hq_not : q ∉ ({x, a, b, y} : Finset (Fin 6)) := (mem_sdiff.mp (hpq_eq ▸ mem_insert_of_mem (mem_singleton_self q))).2
      simp only [mem_insert, mem_singleton, not_or, ← ne_eq] at hp_not hq_not
      have hne_all : [x, a, b, y, p, q].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false, not_or, not_false_eq_true, and_true, ← ne_eq]
        exact ⟨⟨hax.ne.symm, hxb, hxy, hp_not.1.symm, hq_not.1.symm⟩,
               ⟨hab_ne, hya.symm, hp_not.2.1.symm, hq_not.2.1.symm⟩,
               ⟨hby.ne, hp_not.2.2.1.symm, hq_not.2.2.1.symm⟩,
               ⟨hp_not.2.2.2.symm, hq_not.2.2.2.symm⟩,
               hpq⟩
      obtain ⟨σ, h0, h1, h2', h3, h4, h5⟩ := exists_perm6_of_six hne_all
      refine ⟨σ, fun u v huv => ?_⟩
      rcases fin6_cases_eq u with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases fin6_cases_eq v with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try exact (huv.ne rfl).elim
      all_goals try decide
      all_goals (
        try (rw [h0] at huv; have h := (mem_neighborFinset H x _).mpr huv; rw [hxN, mem_singleton] at h; simp_all)
        try (rw [h0] at huv; have h := (mem_neighborFinset H x _).mpr huv.symm; rw [hxN, mem_singleton] at h; simp_all)
        try (rw [h3] at huv; have h := (mem_neighborFinset H y _).mpr huv; rw [hyN, mem_singleton] at h; simp_all)
        try (rw [h3] at huv; have h := (mem_neighborFinset H y _).mpr huv.symm; rw [hyN, mem_singleton] at h; simp_all)
        try (rw [h1] at huv; have h := (mem_neighborFinset H a _).mpr huv; rw [haN] at h; simp_all)
        try (rw [h1] at huv; have h := (mem_neighborFinset H a _).mpr huv.symm; rw [haN] at h; simp_all)
        try (rw [h2'] at huv; have h := (mem_neighborFinset H b _).mpr huv; rw [hbN] at h; simp_all)
        try (rw [h2'] at huv; have h := (mem_neighborFinset H b _).mpr huv.symm; rw [hbN] at h; simp_all))
    · -- P_3 + P_3: x - a - y and p - b - q
      right; right; right; left
      obtain ⟨x, y, hxy, haN, hax, hay⟩ := deg_two_neighbors ha2
      have hxb : x ≠ b := fun h => hab (h ▸ hax)
      have hyb : y ≠ b := fun h => hab (h ▸ hay)
      have hx1 : H.degree x = 1 := hD1_of x hax.ne.symm hxb
      have hy1 : H.degree y = 1 := hD1_of y hay.ne.symm hyb
      have hxN : H.neighborFinset x = {a} := by
        obtain ⟨w, hw, _⟩ := deg_one_neighbor hx1
        have : a ∈ H.neighborFinset x := (mem_neighborFinset H x a).mpr hax.symm
        rw [hw, mem_singleton] at this; subst this; exact hw
      have hyN : H.neighborFinset y = {a} := by
        obtain ⟨w, hw, _⟩ := deg_one_neighbor hy1
        have : a ∈ H.neighborFinset y := (mem_neighborFinset H y a).mpr hay.symm
        rw [hw, mem_singleton] at this; subst this; exact hw
      obtain ⟨p, q, hpq, hbN, hbp, hbq⟩ := deg_two_neighbors hb2
      have hpa : p ≠ a := fun h => hab (h ▸ hbp).symm
      have hqa : q ≠ a := fun h => hab (h ▸ hbq).symm
      have hpx : p ≠ x := fun h => by
        subst h
        have : b ∈ H.neighborFinset p := (mem_neighborFinset H p b).mpr hbp.symm
        rw [hxN, mem_singleton] at this; exact hab_ne this.symm
      have hpy : p ≠ y := fun h => by
        subst h
        have : b ∈ H.neighborFinset p := (mem_neighborFinset H p b).mpr hbp.symm
        rw [hyN, mem_singleton] at this; exact hab_ne this.symm
      have hqx : q ≠ x := fun h => by
        subst h
        have : b ∈ H.neighborFinset q := (mem_neighborFinset H q b).mpr hbq.symm
        rw [hxN, mem_singleton] at this; exact hab_ne this.symm
      have hqy : q ≠ y := fun h => by
        subst h
        have : b ∈ H.neighborFinset q := (mem_neighborFinset H q b).mpr hbq.symm
        rw [hyN, mem_singleton] at this; exact hab_ne this.symm
      have hp1 : H.degree p = 1 := hD1_of p hpa hbp.ne.symm
      have hq1 : H.degree q = 1 := hD1_of q hqa hbq.ne.symm
      have hpN : H.neighborFinset p = {b} := by
        obtain ⟨w, hw, _⟩ := deg_one_neighbor hp1
        have : b ∈ H.neighborFinset p := (mem_neighborFinset H p b).mpr hbp.symm
        rw [hw, mem_singleton] at this; subst this; exact hw
      have hqN : H.neighborFinset q = {b} := by
        obtain ⟨w, hw, _⟩ := deg_one_neighbor hq1
        have : b ∈ H.neighborFinset q := (mem_neighborFinset H q b).mpr hbq.symm
        rw [hw, mem_singleton] at this; subst this; exact hw
      have hne_all : [x, a, y, p, b, q].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false, not_or, not_false_eq_true, and_true, ← ne_eq]
        exact ⟨⟨hax.ne.symm, hxy, hpx.symm, hxb, hqx.symm⟩,
               ⟨hay.ne, hpa.symm, hab_ne, hqa.symm⟩,
               ⟨hpy.symm, hyb, hqy.symm⟩,
               ⟨hbp.ne.symm, hpq⟩,
               hbq.ne⟩
      obtain ⟨σ, h0, h1, h2', h3, h4, h5⟩ := exists_perm6_of_six hne_all
      refine ⟨σ, fun u v huv => ?_⟩
      rcases fin6_cases_eq u with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases fin6_cases_eq v with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try exact (huv.ne rfl).elim
      all_goals try decide
      all_goals (
        try (rw [h0] at huv; have h := (mem_neighborFinset H x _).mpr huv; rw [hxN, mem_singleton] at h; simp_all)
        try (rw [h0] at huv; have h := (mem_neighborFinset H x _).mpr huv.symm; rw [hxN, mem_singleton] at h; simp_all)
        try (rw [h2'] at huv; have h := (mem_neighborFinset H y _).mpr huv; rw [hyN, mem_singleton] at h; simp_all)
        try (rw [h2'] at huv; have h := (mem_neighborFinset H y _).mpr huv.symm; rw [hyN, mem_singleton] at h; simp_all)
        try (rw [h3] at huv; have h := (mem_neighborFinset H p _).mpr huv; rw [hpN, mem_singleton] at h; simp_all)
        try (rw [h3] at huv; have h := (mem_neighborFinset H p _).mpr huv.symm; rw [hpN, mem_singleton] at h; simp_all)
        try (rw [h5] at huv; have h := (mem_neighborFinset H q _).mpr huv; rw [hqN, mem_singleton] at h; simp_all)
        try (rw [h5] at huv; have h := (mem_neighborFinset H q _).mpr huv.symm; rw [hqN, mem_singleton] at h; simp_all)
        try (rw [h1, h4] at huv; exact (hab huv).elim)
        try (rw [h4, h1] at huv; exact (hab huv.symm).elim))

/-- Classify every `H` on `Fin 6` with `Δ(H) ≤ 2` and `|E(H)| = 5` as containing
one of the 4 `< 1/2` complement patterns (`C_5, C_4+K_2, P_6, C_3+P_3`). -/
private lemma classify_maxDeg2_edges5 (H : SimpleGraph (Fin 6))
    (hΔ : ∀ v, H.degree v ≤ 2) (he : H.edgeSet.ncard = 5) :
    (∃ σ : Equiv.Perm (Fin 6), ∀ e ∈ es6C5, H.Adj (σ e.1) (σ e.2)) ∨
    (∃ σ : Equiv.Perm (Fin 6), ∀ e ∈ es6C4K2, H.Adj (σ e.1) (σ e.2)) ∨
    (∃ σ : Equiv.Perm (Fin 6), ∀ e ∈ es6P6, H.Adj (σ e.1) (σ e.2)) ∨
    (∃ σ : Equiv.Perm (Fin 6), ∀ e ∈ es6C3P3, H.Adj (σ e.1) (σ e.2)) := by
  let D2 := univ.filter (fun v : Fin 6 => H.degree v = 2)
  let D1 := univ.filter (fun v : Fin 6 => H.degree v = 1)
  let D0 := univ.filter (fun v : Fin 6 => H.degree v = 0)
  have hsum : 2 * D2.card + D1.card = 10 := by
    have hdeg_sum : ∑ v : Fin 6, H.degree v = 10 := by
      rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
      have hcard : H.edgeFinset.card = 5 := by
        change H.edgeSet.toFinset.card = 5
        rw [← Set.ncard_eq_toFinset_card']; exact he
      omega
    have hdecomp : ∑ v : Fin 6, H.degree v = 2 * D2.card + D1.card := by
      have hpt : ∀ v : Fin 6, H.degree v = (if H.degree v = 2 then 2 else 0) + (if H.degree v = 1 then 1 else 0) := by
        intro v
        by_cases h2' : H.degree v = 2
        · simp [h2']
        · by_cases h1' : H.degree v = 1
          · simp [h1']
          · have := hΔ v
            have h0' : H.degree v = 0 := by omega
            simp [h0']
      calc
        ∑ v : Fin 6, H.degree v
            = ∑ v : Fin 6, ((if H.degree v = 2 then 2 else 0) + (if H.degree v = 1 then 1 else 0)) :=
              Finset.sum_congr rfl fun v _ => hpt v
        _ = (∑ v : Fin 6, if H.degree v = 2 then 2 else 0) + (∑ v : Fin 6, if H.degree v = 1 then 1 else 0) :=
              Finset.sum_add_distrib
        _ = 2 * D2.card + D1.card := by
              rw [Finset.sum_ite, Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const_zero,
                add_zero, add_zero, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
              simp only [D2, D1]; ring
    omega
  have htot : D2.card + D1.card + D0.card = 6 := by
    have hdisj12 : Disjoint D2 D1 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
    have hdisj120 : Disjoint (D2 ∪ D1) D0 := Finset.disjoint_left.mpr fun v hv1 hv0 => by
      have h0 := (mem_filter.mp hv0).2
      rcases mem_union.mp hv1 with h | h <;> (have := (mem_filter.mp h).2; omega)
    have hunion : D2 ∪ D1 ∪ D0 = univ := by
      ext v; simp only [D2, D1, D0, mem_union, mem_filter, mem_univ, true_and, iff_true]
      have := hΔ v; omega
    have := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdisj120, card_union_of_disjoint hdisj12, card_univ, Fintype.card_fin] at this
    exact this
  have hdeg0_no : ∀ x y : Fin 6, H.degree x = 0 → ¬ H.Adj x y := fun x y hx hxy => by
    have : 0 < (H.neighborFinset x).card := card_pos.mpr ⟨y, (mem_neighborFinset H x y).mpr hxy⟩
    rw [card_neighborFinset_eq_degree] at this; omega
  rcases (show (D2.card = 5 ∧ D1.card = 0) ∨ (D2.card = 4 ∧ D1.card = 2) by omega) with
    ⟨h2, h1⟩ | ⟨h2, h1⟩
  · -- Case (2,2,2,2,2,0): C_5
    left
    have hD2_closed : ∀ x ∈ D2, ∀ y, H.Adj x y → y ∈ D2 := by
      intro x _ y hxy
      have hy0 : H.degree y ≠ 0 := fun h => hdeg0_no y x h hxy.symm
      have hy1 : H.degree y ≠ 1 := fun h => by
        have hyD1 : y ∈ D1 := mem_filter.mpr ⟨mem_univ _, h⟩
        have := card_pos.mpr ⟨y, hyD1⟩; omega
      exact mem_filter.mpr ⟨mem_univ _, by have := hΔ y; omega⟩
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < D2.card)
    obtain ⟨v₁, v₄, hv14, hv0N, h01, h04⟩ := deg_two_neighbors ((mem_filter.mp hv₀).2)
    have hv₁ : v₁ ∈ D2 := hD2_closed v₀ hv₀ v₁ h01
    have hv₄ : v₄ ∈ D2 := hD2_closed v₀ hv₀ v₄ h04
    have hv1_rem : (H.neighborFinset v₁ \ {v₀}).card = 1 := by
      have h0in : v₀ ∈ H.neighborFinset v₁ := (mem_neighborFinset H v₁ v₀).mpr h01.symm
      rw [card_sdiff_of_subset (singleton_subset_iff.mpr h0in), card_neighborFinset_eq_degree,
        (mem_filter.mp hv₁).2, card_singleton]
    obtain ⟨v₂, hv2_eq⟩ := Finset.card_eq_one.mp hv1_rem
    have h12 : H.Adj v₁ v₂ := (mem_neighborFinset H v₁ v₂).mp (mem_sdiff.mp (hv2_eq ▸ mem_singleton_self v₂)).1
    have hv20 : v₂ ≠ v₀ := fun h => (mem_sdiff.mp (hv2_eq ▸ mem_singleton_self v₂)).2 (mem_singleton.mpr h)
    have hv₂ : v₂ ∈ D2 := hD2_closed v₁ hv₁ v₂ h12
    have hv24 : v₂ ≠ v₄ := by
      intro heq; subst heq
      have hv1N : H.neighborFinset v₁ = {v₀, v₂} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro w hw; rcases mem_insert.mp hw with hw0 | hw'
          · rw [hw0]; exact (mem_neighborFinset H v₁ v₀).mpr h01.symm
          · rw [mem_singleton.mp hw']; exact (mem_neighborFinset H v₁ v₂).mpr h12
        · rw [card_neighborFinset_eq_degree, (mem_filter.mp hv₁).2,
            card_insert_of_notMem (by simp [hv20.symm]), card_singleton]
      have hv2N : H.neighborFinset v₂ = {v₀, v₁} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro w hw; rcases mem_insert.mp hw with hw0 | hw'
          · rw [hw0]; exact (mem_neighborFinset H v₂ v₀).mpr h04.symm
          · rw [mem_singleton.mp hw']; exact (mem_neighborFinset H v₂ v₁).mpr h12.symm
        · rw [card_neighborFinset_eq_degree, (mem_filter.mp hv₂).2,
            card_insert_of_notMem (by simp [h01.ne]), card_singleton]
      have hsub3 : ({v₀, v₁, v₂} : Finset (Fin 6)) ⊆ D2 := by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      refine no_two_reg_on_two (H := H) (S := D2 \ {v₀, v₁, v₂}) ?_
        (fun u hu => (mem_filter.mp (mem_sdiff.mp hu).1).2) ?_
      · rw [card_sdiff_of_subset hsub3, h2, card_insert_of_notMem (by simp [h01.ne, hv20.symm]),
          card_insert_of_notMem (by simp [h12.ne]), card_singleton]
      · intro u hu v huv
        obtain ⟨huD2, hunot⟩ := mem_sdiff.mp hu
        refine mem_sdiff.mpr ⟨hD2_closed u huD2 v huv, ?_⟩
        intro hv3
        simp only [mem_insert, mem_singleton] at hv3 hunot
        rcases hv3 with hv' | hv' | hv'
        · rw [hv'] at huv
          have : u ∈ H.neighborFinset v₀ := (mem_neighborFinset H v₀ u).mpr huv.symm
          rw [hv0N] at this; simp at this; rcases this with rfl | rfl <;> simp at hunot
        · rw [hv'] at huv
          have : u ∈ H.neighborFinset v₁ := (mem_neighborFinset H v₁ u).mpr huv.symm
          rw [hv1N] at this; simp at this; rcases this with rfl | rfl <;> simp at hunot
        · rw [hv'] at huv
          have : u ∈ H.neighborFinset v₂ := (mem_neighborFinset H v₂ u).mpr huv.symm
          rw [hv2N] at this; simp at this; rcases this with rfl | rfl <;> simp at hunot
    have hrem1 : (D2 \ {v₀, v₁, v₂, v₄}).card = 1 := by
      have hsub4 : ({v₀, v₁, v₂, v₄} : Finset (Fin 6)) ⊆ D2 := by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> assumption
      rw [card_sdiff_of_subset hsub4, h2,
        card_insert_of_notMem (by simp [h01.ne, hv20.symm, h04.ne]),
        card_insert_of_notMem (by simp [h12.ne, hv14]),
        card_insert_of_notMem (by simp [hv24]), card_singleton]
    obtain ⟨v₃, hv3_eq⟩ := Finset.card_eq_one.mp hrem1
    have hv₃ : v₃ ∈ D2 := (mem_sdiff.mp (hv3_eq ▸ mem_singleton_self v₃)).1
    have hv3not : v₃ ∉ ({v₀, v₁, v₂, v₄} : Finset (Fin 6)) :=
      (mem_sdiff.mp (hv3_eq ▸ mem_singleton_self v₃)).2
    simp only [mem_insert, mem_singleton, not_or, ← ne_eq] at hv3not
    obtain ⟨hv30, hv31, hv32, hv34⟩ := hv3not
    have hD2_eq : D2 = {v₀, v₁, v₂, v₃, v₄} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl <;> assumption
      · rw [h2, card_insert_of_notMem (by simp [h01.ne, hv20.symm, hv30.symm, h04.ne]),
          card_insert_of_notMem (by simp [h12.ne, hv31.symm, hv14]),
          card_insert_of_notMem (by simp [hv32.symm, hv24]),
          card_insert_of_notMem (by simp [hv34]), card_singleton]
    have hv1N : H.neighborFinset v₁ = {v₀, v₂} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro w hw; rcases mem_insert.mp hw with hw0 | hw'
        · rw [hw0]; exact (mem_neighborFinset H v₁ v₀).mpr h01.symm
        · rw [mem_singleton.mp hw']; exact (mem_neighborFinset H v₁ v₂).mpr h12
      · rw [card_neighborFinset_eq_degree, (mem_filter.mp hv₁).2,
          card_insert_of_notMem (by simp [hv20.symm]), card_singleton]
    have hv3N_sub : H.neighborFinset v₃ ⊆ {v₂, v₄} := by
      intro w hw
      have h3w := (mem_neighborFinset H v₃ w).mp hw
      have hwD2 := hD2_closed v₃ hv₃ w h3w
      rw [hD2_eq] at hwD2
      simp only [mem_insert, mem_singleton] at hwD2 ⊢
      rcases hwD2 with hw' | hw' | hw' | hw' | hw'
      · rw [hw'] at h3w
        have : v₃ ∈ H.neighborFinset v₀ := (mem_neighborFinset H v₀ v₃).mpr h3w.symm
        rw [hv0N] at this; simp [hv31, hv34] at this
      · rw [hw'] at h3w
        have : v₃ ∈ H.neighborFinset v₁ := (mem_neighborFinset H v₁ v₃).mpr h3w.symm
        rw [hv1N] at this; simp [hv30, hv32] at this
      · exact Or.inl hw'
      · rw [hw'] at h3w; exact (h3w.ne rfl).elim
      · exact Or.inr hw'
    have hv3N : H.neighborFinset v₃ = {v₂, v₄} := by
      refine Finset.eq_of_subset_of_card_le hv3N_sub ?_
      rw [card_neighborFinset_eq_degree, (mem_filter.mp hv₃).2,
        card_insert_of_notMem (by simp [hv24]), card_singleton]
    have h23 : H.Adj v₂ v₃ := ((mem_neighborFinset H v₃ v₂).mp (hv3N ▸ mem_insert_self v₂ {v₄})).symm
    have h34 : H.Adj v₃ v₄ := (mem_neighborFinset H v₃ v₄).mp (hv3N ▸ mem_insert_of_mem (mem_singleton_self v₄))
    obtain ⟨σ, hs0, hs1, hs2, hs3, hs4⟩ :=
      exists_perm6_of_five h01.ne hv20.symm hv30.symm h04.ne h12.ne hv31.symm hv14 hv32.symm hv24 hv34
    refine ⟨σ, fun e he => ?_⟩
    simp only [es6C5, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · simpa [hs0, hs1] using h01
    · simpa [hs1, hs2] using h12
    · simpa [hs2, hs3] using h23
    · simpa [hs3, hs4] using h34
    · simpa [hs4, hs0] using h04.symm
  · -- Case (2,2,2,2,1,1): C_4+K_2, C_3+P_3, or P_6
    obtain ⟨x, y, hxy_ne, hD1eq⟩ := Finset.card_eq_two.mp h1
    have hxD1 : x ∈ D1 := hD1eq ▸ mem_insert_self x {y}
    have hyD1 : y ∈ D1 := hD1eq ▸ mem_insert_of_mem (mem_singleton_self y)
    have hx1 : H.degree x = 1 := (mem_filter.mp hxD1).2
    have hy1 : H.degree y = 1 := (mem_filter.mp hyD1).2
    have hD0_zero : D0.card = 0 := by omega
    have hD2_of : ∀ v : Fin 6, v ≠ x → v ≠ y → v ∈ D2 := by
      intro v hvx hvy
      have hv0 : H.degree v ≠ 0 := fun h => by
        have hvD0 : v ∈ D0 := mem_filter.mpr ⟨mem_univ _, h⟩
        have := card_pos.mpr ⟨v, hvD0⟩; omega
      have hv1 : H.degree v ≠ 1 := fun h => by
        have : v ∈ D1 := mem_filter.mpr ⟨mem_univ _, h⟩
        rw [hD1eq] at this; simp [hvx, hvy] at this
      exact mem_filter.mpr ⟨mem_univ _, by have := hΔ v; omega⟩
    by_cases hxy : H.Adj x y
    · -- C_4 + K_2
      right; left
      have hxN : H.neighborFinset x = {y} := by
        obtain ⟨w, hw, _⟩ := deg_one_neighbor hx1
        have : y ∈ H.neighborFinset x := (mem_neighborFinset H x y).mpr hxy
        rw [hw, mem_singleton] at this; subst this; exact hw
      have hyN : H.neighborFinset y = {x} := by
        obtain ⟨w, hw, _⟩ := deg_one_neighbor hy1
        have : x ∈ H.neighborFinset y := (mem_neighborFinset H y x).mpr hxy.symm
        rw [hw, mem_singleton] at this; subst this; exact hw
      have hD2_closed : ∀ u ∈ D2, ∀ v, H.Adj u v → v ∈ D2 := by
        intro u hu v huv
        have hu2 := (mem_filter.mp hu).2
        refine hD2_of v (fun h => ?_) (fun h => ?_)
        · rw [h] at huv
          have : u ∈ H.neighborFinset x := (mem_neighborFinset H x u).mpr huv.symm
          rw [hxN, mem_singleton] at this; subst this; omega
        · rw [h] at huv
          have : u ∈ H.neighborFinset y := (mem_neighborFinset H y u).mpr huv.symm
          rw [hyN, mem_singleton] at this; subst this; omega
      obtain ⟨a, b, c, d, hnd, hD2eq, hab, hbc, hcd, hda, _, _⟩ :=
        two_reg_on_four h2 (fun u hu => (mem_filter.mp hu).2) hD2_closed
      have haD2 : a ∈ D2 := by rw [hD2eq]; simp
      have hbD2 : b ∈ D2 := by rw [hD2eq]; simp
      have hcD2 : c ∈ D2 := by rw [hD2eq]; simp
      have hdD2 : d ∈ D2 := by rw [hD2eq]; simp
      have ha2 : H.degree a = 2 := (mem_filter.mp haD2).2
      have hb2 : H.degree b = 2 := (mem_filter.mp hbD2).2
      have hc2 : H.degree c = 2 := (mem_filter.mp hcD2).2
      have hd2 : H.degree d = 2 := (mem_filter.mp hdD2).2
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false, not_or, not_false_eq_true, and_true, ← ne_eq] at hnd
      obtain ⟨⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩ := hnd
      have hnd6 : [a, b, c, d, x, y].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false, not_or, not_false_eq_true, and_true, ← ne_eq]
        exact ⟨⟨h12, h13, h14, fun h => by rw [h] at ha2; omega, fun h => by rw [h] at ha2; omega⟩,
               ⟨h23, h24, fun h => by rw [h] at hb2; omega, fun h => by rw [h] at hb2; omega⟩,
               ⟨h34, fun h => by rw [h] at hc2; omega, fun h => by rw [h] at hc2; omega⟩,
               ⟨fun h => by rw [h] at hd2; omega, fun h => by rw [h] at hd2; omega⟩,
               hxy_ne⟩
      obtain ⟨σ, hs0, hs1, hs2, hs3, hs4, hs5⟩ := exists_perm6_of_six hnd6
      refine ⟨σ, fun e he => ?_⟩
      simp only [es6C4K2, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · simpa [hs0, hs1] using hab
      · simpa [hs1, hs2] using hbc
      · simpa [hs2, hs3] using hcd
      · simpa [hs3, hs0] using hda
      · simpa [hs4, hs5] using hxy
    · -- ¬ H.Adj x y: either C_3 + P_3 or P_6
      obtain ⟨a, hxN, hxa⟩ := deg_one_neighbor hx1
      obtain ⟨b, hyN, hyb⟩ := deg_one_neighbor hy1
      have haD2 : a ∈ D2 := hD2_of a hxa.ne.symm (fun h => hxy (h ▸ hxa))
      have hbD2 : b ∈ D2 := hD2_of b (fun h => hxy (h ▸ hyb).symm) hyb.ne.symm
      by_cases hab : a = b
      · -- C_3 + P_3
        right; right; right
        subst hab
        have haN : H.neighborFinset a = {x, y} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro w hw; rcases mem_insert.mp hw with hwx | hw'
            · rw [hwx]; exact (mem_neighborFinset H a x).mpr hxa.symm
            · rw [mem_singleton.mp hw']; exact (mem_neighborFinset H a y).mpr hyb.symm
          · rw [card_neighborFinset_eq_degree, (mem_filter.mp haD2).2,
              card_insert_of_notMem (by simp [hxy_ne]), card_singleton]
        have hrem3 : (D2.erase a).card = 3 := by rw [card_erase_of_mem haD2, h2]
        obtain ⟨p, q, r, hpq, hpr, hqr, hrem_eq⟩ := Finset.card_eq_three.mp hrem3
        have hp : p ∈ D2.erase a := hrem_eq ▸ by simp
        have hq : q ∈ D2.erase a := hrem_eq ▸ by simp
        have hr : r ∈ D2.erase a := hrem_eq ▸ by simp
        have hp2 := (mem_filter.mp (mem_erase.mp hp).2).2
        have hq2 := (mem_filter.mp (mem_erase.mp hq).2).2
        have hr2 := (mem_filter.mp (mem_erase.mp hr).2).2
        have hcl3 : ∀ u ∈ ({p, q, r} : Finset (Fin 6)), ∀ v, H.Adj u v → v ∈ ({p, q, r} : Finset (Fin 6)) := by
          intro u hu v huv
          have hu' : u ∈ D2.erase a := hrem_eq.symm ▸ hu
          have hua : u ≠ a := (mem_erase.mp hu').1
          have hu2 := (mem_filter.mp (mem_erase.mp hu').2).2
          rw [← hrem_eq]
          refine mem_erase.mpr ⟨fun h => ?_, hD2_of v (fun h => ?_) (fun h => ?_)⟩
          · rw [h] at huv
            have : u ∈ H.neighborFinset a := (mem_neighborFinset H a u).mpr huv.symm
            rw [haN] at this; simp only [mem_insert, mem_singleton] at this
            rcases this with rfl | rfl <;> omega
          · rw [h] at huv
            have : u ∈ H.neighborFinset x := (mem_neighborFinset H x u).mpr huv.symm
            rw [hxN, mem_singleton] at this; exact hua this
          · rw [h] at huv
            have : u ∈ H.neighborFinset y := (mem_neighborFinset H y u).mpr huv.symm
            rw [hyN, mem_singleton] at this; exact hua this
        obtain ⟨hpq_e, hqr_e, hrp_e⟩ := two_reg_on_three hpq hpr hqr hp2 hq2 hr2 hcl3
        have ha2 := (mem_filter.mp haD2).2
        have hnd6 : [p, q, r, x, a, y].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false, not_or, not_false_eq_true, and_true, ← ne_eq]
          exact ⟨⟨hpq, hpr, fun h => by rw [h] at hp2; omega, (mem_erase.mp hp).1, fun h => by rw [h] at hp2; omega⟩,
                 ⟨hqr, fun h => by rw [h] at hq2; omega, (mem_erase.mp hq).1, fun h => by rw [h] at hq2; omega⟩,
                 ⟨fun h => by rw [h] at hr2; omega, (mem_erase.mp hr).1, fun h => by rw [h] at hr2; omega⟩,
                 ⟨hxa.ne, hxy_ne⟩,
                 hyb.ne.symm⟩
        obtain ⟨σ, hs0, hs1, hs2, hs3, hs4, hs5⟩ := exists_perm6_of_six hnd6
        refine ⟨σ, fun e he => ?_⟩
        simp only [es6C3P3, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl
        · simpa [hs0, hs1] using hpq_e
        · simpa [hs1, hs2] using hqr_e
        · simpa [hs2, hs0] using hrp_e
        · simpa [hs3, hs4] using hxa
        · simpa [hs4, hs5] using hyb.symm
      · -- a ≠ b: P_6 (x - a - c - d - b - y)
        right; right; left
        have ha2 := (mem_filter.mp haD2).2
        have hb2 := (mem_filter.mp hbD2).2
        have ha_rem : (H.neighborFinset a \ {x}).card = 1 := by
          have hxin : x ∈ H.neighborFinset a := (mem_neighborFinset H a x).mpr hxa.symm
          rw [card_sdiff_of_subset (singleton_subset_iff.mpr hxin), card_neighborFinset_eq_degree, ha2, card_singleton]
        obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp ha_rem
        have hac : H.Adj a c := (mem_neighborFinset H a c).mp (mem_sdiff.mp (hc_eq ▸ mem_singleton_self c)).1
        have hcx : c ≠ x := fun h => (mem_sdiff.mp (hc_eq ▸ mem_singleton_self c)).2 (mem_singleton.mpr h)
        have hcy : c ≠ y := fun h => by
          rw [h] at hac
          have : a ∈ H.neighborFinset y := (mem_neighborFinset H y a).mpr hac.symm
          rw [hyN, mem_singleton] at this; exact hab this
        have hcD2 : c ∈ D2 := hD2_of c hcx hcy
        have haN : H.neighborFinset a = {x, c} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro w hw; rcases mem_insert.mp hw with hwx | hw'
            · rw [hwx]; exact (mem_neighborFinset H a x).mpr hxa.symm
            · rw [mem_singleton.mp hw']; exact (mem_neighborFinset H a c).mpr hac
          · rw [card_neighborFinset_eq_degree, ha2, card_insert_of_notMem (by simp [hcx.symm]), card_singleton]
        have hcb : c ≠ b := by
          intro h; subst h
          have hbN : H.neighborFinset c = {a, y} := by
            refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
            · intro w hw; rcases mem_insert.mp hw with hwa | hw'
              · rw [hwa]; exact (mem_neighborFinset H c a).mpr hac.symm
              · rw [mem_singleton.mp hw']; exact (mem_neighborFinset H c y).mpr hyb.symm
            · rw [card_neighborFinset_eq_degree, hb2,
                card_insert_of_notMem (by simp; intro h; rw [h] at ha2; omega), card_singleton]
          have hsub2 : ({a, c} : Finset (Fin 6)) ⊆ D2 := by
            intro w hw; rcases mem_insert.mp hw with rfl | hw'
            · exact haD2
            · rw [mem_singleton.mp hw']; exact hbD2
          refine no_two_reg_on_two (H := H) (S := D2 \ {a, c})
            (by rw [card_sdiff_of_subset hsub2, h2, card_insert_of_notMem (by simp [hab]), card_singleton])
            (fun u hu => (mem_filter.mp (mem_sdiff.mp hu).1).2) ?_
          intro u hu v huv
          obtain ⟨huD2, hunot⟩ := mem_sdiff.mp hu
          have hu2 := (mem_filter.mp huD2).2
          have hua : u ≠ a := fun h => hunot (h ▸ by simp)
          have huc : u ≠ c := fun h => hunot (h ▸ by simp)
          refine mem_sdiff.mpr ⟨hD2_of v (fun h => ?_) (fun h => ?_), ?_⟩
          · rw [h] at huv
            have : u ∈ H.neighborFinset x := (mem_neighborFinset H x u).mpr huv.symm
            rw [hxN, mem_singleton] at this; exact hua this
          · rw [h] at huv
            have : u ∈ H.neighborFinset y := (mem_neighborFinset H y u).mpr huv.symm
            rw [hyN, mem_singleton] at this; exact huc this
          · intro hv2; simp only [mem_insert, mem_singleton] at hv2
            rcases hv2 with hva | hvc
            · rw [hva] at huv
              have : u ∈ H.neighborFinset a := (mem_neighborFinset H a u).mpr huv.symm
              rw [haN] at this; simp only [mem_insert, mem_singleton] at this
              rcases this with rfl | rfl
              · omega
              · exact huc rfl
            · rw [hvc] at huv
              have : u ∈ H.neighborFinset c := (mem_neighborFinset H c u).mpr huv.symm
              rw [hbN] at this; simp only [mem_insert, mem_singleton] at this
              rcases this with rfl | rfl
              · exact hua rfl
              · omega
        have hrem1 : (D2 \ {a, b, c}).card = 1 := by
          have hsub3 : ({a, b, c} : Finset (Fin 6)) ⊆ D2 := by
            intro w hw; simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl | rfl <;> assumption
          rw [card_sdiff_of_subset hsub3, h2,
            card_insert_of_notMem (by simp [hab, hac.ne]),
            card_insert_of_notMem (by simp [hcb.symm]), card_singleton]
        obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hrem1
        have hdD2 : d ∈ D2 := (mem_sdiff.mp (hd_eq ▸ mem_singleton_self d)).1
        have hd2 := (mem_filter.mp hdD2).2
        have hdnot : d ∉ ({a, b, c} : Finset (Fin 6)) :=
          (mem_sdiff.mp (hd_eq ▸ mem_singleton_self d)).2
        simp only [mem_insert, mem_singleton, not_or, ← ne_eq] at hdnot
        obtain ⟨hda, hdb, hdc⟩ := hdnot
        have hD2eq : D2 = {a, b, c, d} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro w hw; simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl | rfl | rfl <;> assumption
          · rw [h2, card_insert_of_notMem (by simp [hab, hac.ne, hda.symm]),
              card_insert_of_notMem (by simp [hcb.symm, hdb.symm]),
              card_insert_of_notMem (by simp [hdc.symm]), card_singleton]
        have hdN_sub : H.neighborFinset d ⊆ {c, b} := by
          intro v hv
          have hdv := (mem_neighborFinset H d v).mp hv
          have hvD2 : v ∈ D2 := hD2_of v (fun h => by
            rw [h] at hdv; have : d ∈ H.neighborFinset x := (mem_neighborFinset H x d).mpr hdv.symm
            rw [hxN, mem_singleton] at this; exact hda this) (fun h => by
            rw [h] at hdv; have : d ∈ H.neighborFinset y := (mem_neighborFinset H y d).mpr hdv.symm
            rw [hyN, mem_singleton] at this; exact hdb this)
          rw [hD2eq] at hvD2
          simp only [mem_insert, mem_singleton] at hvD2 ⊢
          rcases hvD2 with hva | rfl | rfl | rfl
          · rw [hva] at hdv
            have : d ∈ H.neighborFinset a := (mem_neighborFinset H a d).mpr hdv.symm
            rw [haN] at this; simp only [mem_insert, mem_singleton] at this
            rcases this with rfl | rfl
            · omega
            · exact (hdc rfl).elim
          · exact Or.inr rfl
          · exact Or.inl rfl
          · exact (hdv.ne rfl).elim
        have hdN : H.neighborFinset d = {c, b} := by
          refine Finset.eq_of_subset_of_card_le hdN_sub ?_
          rw [card_neighborFinset_eq_degree, hd2, card_insert_of_notMem (by simp [hcb]), card_singleton]
        have hcd_adj : H.Adj c d := ((mem_neighborFinset H d c).mp (hdN ▸ mem_insert_self c {b})).symm
        have hdb_adj : H.Adj d b := (mem_neighborFinset H d b).mp (hdN ▸ mem_insert_of_mem (mem_singleton_self b))
        have hnd6 : [x, a, c, d, b, y].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false, not_or, not_false_eq_true, and_true, ← ne_eq]
          exact ⟨⟨hxa.ne, hcx.symm, fun h => by rw [h] at hx1; omega, fun h => by rw [h] at hx1; omega, hxy_ne⟩,
                 ⟨hac.ne, hda.symm, hab, fun h => by rw [h] at ha2; omega⟩,
                 ⟨hdc.symm, hcb, hcy⟩,
                 ⟨hdb, fun h => by rw [h] at hd2; omega⟩,
                 hyb.ne.symm⟩
        obtain ⟨σ, hs0, hs1, hs2, hs3, hs4, hs5⟩ := exists_perm6_of_six hnd6
        refine ⟨σ, fun e he => ?_⟩
        simp only [es6P6, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl
        · simpa [hs0, hs1] using hxa
        · simpa [hs1, hs2] using hac
        · simpa [hs2, hs3] using hcd_adj
        · simpa [hs3, hs4] using hdb_adj
        · simpa [hs4, hs5] using hyb.symm

/-- No graph on `Fin 6` is half-connected. -/
theorem no_half_order_six (G : SimpleGraph (Fin 6)) : ¬ IsHalfConnected G := by
  intro hhalf
  have hdeg2 := half_min_deg_ge_two (by omega) hhalf
  let H : SimpleGraph (Fin 6) := Gᶜ
  have hH_adj : ∀ u v : Fin 6, H.Adj u v ↔ u ≠ v ∧ ¬ G.Adj u v := by
    intro u v; simp [H, SimpleGraph.compl_adj]
  have hH_deg : ∀ v : Fin 6, H.degree v ≤ 3 := by
    intro v
    have hdisj : Disjoint (G.neighborFinset v) (H.neighborFinset v) :=
      Finset.disjoint_left.mpr fun w hwG hwH =>
        ((hH_adj v w).mp ((mem_neighborFinset H v w).mp hwH)).2 ((mem_neighborFinset G v w).mp hwG)
    have hunion : G.neighborFinset v ∪ H.neighborFinset v = univ.erase v := by
      ext w
      simp only [mem_union, mem_neighborFinset, mem_erase, mem_univ, and_true, hH_adj]
      constructor
      · rintro (h | ⟨hne, _⟩)
        · exact h.ne.symm
        · exact hne.symm
      · intro hne
        by_cases hadj : G.Adj v w
        · exact Or.inl hadj
        · exact Or.inr ⟨hne.symm, hadj⟩
    have hcard := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdisj, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree,
      card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at hcard
    have := hdeg2 v
    omega
  by_cases hdeg3 : ∃ u : Fin 6, H.degree u = 3
  · -- Case 1: Δ(H) = 3. Either some leaf of the K_{1,3} star has another neighbor (paw / chair),
    -- or H embeds into K_{1,3} + K_2!
    obtain ⟨u, hu⟩ := hdeg3
    rw [← card_neighborFinset_eq_degree] at hu
    obtain ⟨a, b, c, hab, hac, hbc, hNu⟩ := Finset.card_eq_three.mp hu
    have hua : H.Adj u a := (mem_neighborFinset H u a).mp (hNu ▸ by simp)
    have hub : H.Adj u b := (mem_neighborFinset H u b).mp (hNu ▸ by simp)
    have huc : H.Adj u c := (mem_neighborFinset H u c).mp (hNu ▸ by simp)
    have hrem2 : (univ \ ({u, a, b, c} : Finset (Fin 6))).card = 2 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        card_insert_of_notMem (by simp [hua.ne, hub.ne, huc.ne]),
        card_insert_of_notMem (by simp [hab, hac]),
        card_insert_of_notMem (by simp [hbc]), card_singleton]
    obtain ⟨x, y, hxy, hrem_eq⟩ := Finset.card_eq_two.mp hrem2
    have hxnot : x ∉ ({u, a, b, c} : Finset (Fin 6)) :=
      (mem_sdiff.mp (hrem_eq ▸ mem_insert_self x {y})).2
    have hynot : y ∉ ({u, a, b, c} : Finset (Fin 6)) :=
      (mem_sdiff.mp (hrem_eq ▸ mem_insert_of_mem (mem_singleton_self y))).2
    simp only [mem_insert, mem_singleton, not_or, ← ne_eq] at hxnot hynot
    have hnd6 : [u, a, b, c, x, y].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false, not_or, not_false_eq_true, and_true, ← ne_eq]
      exact ⟨⟨hua.ne, hub.ne, huc.ne, hxnot.1.symm, hynot.1.symm⟩,
             ⟨hab, hac, hxnot.2.1.symm, hynot.2.1.symm⟩,
             ⟨hbc, hxnot.2.2.1.symm, hynot.2.2.1.symm⟩,
             ⟨hxnot.2.2.2.symm, hynot.2.2.2.symm⟩,
             hxy⟩
    obtain ⟨σ, h0, h1, h2, h3, h4, h5⟩ := exists_perm6_of_six hnd6
    by_cases hextra : ∃ i ∈ ({1, 2, 3} : Finset (Fin 6)), ∃ j : Fin 6, j ≠ 0 ∧ H.Adj (σ i) (σ j)
    · obtain ⟨i, hi, j, hj0, hij⟩ := hextra
      have hne_ij : i ≠ j := fun h => hij.ne (congrArg σ h)
      have hnot_g : ∀ p q : Fin 6, H.Adj p q → ¬ G.Adj p q := fun p q h => ((hH_adj p q).mp h).2
      have hu_star : ∀ k ∈ ({1, 2, 3} : Finset (Fin 6)), H.Adj (σ 0) (σ k) := by
        intro k hk
        simp only [mem_insert, mem_singleton] at hk
        rcases hk with rfl | rfl | rfl
        · rwa [h0, h1]
        · rwa [h0, h2]
        · rwa [h0, h3]
      by_cases hj123 : j ∈ ({1, 2, 3} : Finset (Fin 6))
      · -- Contains paw!
        have hrem1 : (({1, 2, 3} : Finset (Fin 6)) \ {i, j}).card = 1 := by
          have hsub : ({i, j} : Finset (Fin 6)) ⊆ {1, 2, 3} := by
            intro z hz; rcases mem_insert.mp hz with rfl | hz'
            · exact hi
            · rw [mem_singleton.mp hz']; exact hj123
          rw [card_sdiff_of_subset hsub, card_insert_of_notMem (by decide),
            card_insert_of_notMem (by decide), card_singleton,
            card_insert_of_notMem (by simp [hne_ij]), card_singleton]
        obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp hrem1
        have hk : k ∈ ({1, 2, 3} : Finset (Fin 6)) := (mem_sdiff.mp (hk_eq ▸ mem_singleton_self k)).1
        have hk_not : k ∉ ({i, j} : Finset (Fin 6)) := (mem_sdiff.mp (hk_eq ▸ mem_singleton_self k)).2
        simp only [mem_insert, mem_singleton, not_or, ← ne_eq] at hk_not
        have hi0 : i ≠ 0 := by
          simp only [mem_insert, mem_singleton] at hi
          rcases hi with rfl | rfl | rfl <;> decide
        have hk0 : k ≠ 0 := by
          simp only [mem_insert, mem_singleton] at hk
          rcases hk with rfl | rfl | rfl <;> decide
        obtain ⟨τ, ht0, ht1, ht2, ht3⟩ :=
          exists_perm_of_quad hi0.symm hj0.symm hk0.symm hne_ij hk_not.1.symm hk_not.2.symm
        refine not_half_of_comp_contains es6Paw (τ.trans σ) ?_ dp6_paw_lt hhalf
        intro e he
        simp only [es6Paw, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact hnot_g _ _ (by change H.Adj (σ (τ 0)) (σ (τ 1)); rw [ht0, ht1]; exact hu_star i hi)
        · exact hnot_g _ _ (by change H.Adj (σ (τ 0)) (σ (τ 2)); rw [ht0, ht2]; exact hu_star j hj123)
        · exact hnot_g _ _ (by change H.Adj (σ (τ 0)) (σ (τ 3)); rw [ht0, ht3]; exact hu_star k hk)
        · exact hnot_g _ _ (by change H.Adj (σ (τ 1)) (σ (τ 2)); rw [ht1, ht2]; exact hij)
      · -- j ∈ {4, 5}: contains chair!
        have hrem2' : (({1, 2, 3} : Finset (Fin 6)).erase i).card = 2 := by
          rw [card_erase_of_mem hi, card_insert_of_notMem (by decide),
            card_insert_of_notMem (by decide), card_singleton]
        obtain ⟨k₁, k₂, hk12, hk_eq⟩ := Finset.card_eq_two.mp hrem2'
        have hk₁ : k₁ ∈ ({1, 2, 3} : Finset (Fin 6)) := (mem_erase.mp (hk_eq ▸ mem_insert_self k₁ {k₂})).2
        have hk₂ : k₂ ∈ ({1, 2, 3} : Finset (Fin 6)) := (mem_erase.mp (hk_eq ▸ mem_insert_of_mem (mem_singleton_self k₂))).2
        have hk₁i : k₁ ≠ i := (mem_erase.mp (hk_eq ▸ mem_insert_self k₁ {k₂})).1
        have hk₂i : k₂ ≠ i := (mem_erase.mp (hk_eq ▸ mem_insert_of_mem (mem_singleton_self k₂))).1
        have hne0 : ∀ z ∈ ({1, 2, 3} : Finset (Fin 6)), z ≠ 0 := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> decide
        have hk₁j : k₁ ≠ j := fun h => hj123 (h ▸ hk₁)
        have hk₂j : k₂ ≠ j := fun h => hj123 (h ▸ hk₂)
        obtain ⟨τ, ht0, ht1, ht2, ht3, ht4⟩ :=
          exists_perm6_of_five (hne0 i hi).symm (hne0 k₁ hk₁).symm (hne0 k₂ hk₂).symm hj0.symm
            hk₁i.symm hk₂i.symm hne_ij hk12 hk₁j hk₂j
        refine not_half_of_comp_contains es6Chair (τ.trans σ) ?_ dp6_chair_lt hhalf
        intro e he
        simp only [es6Chair, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact hnot_g _ _ (by change H.Adj (σ (τ 0)) (σ (τ 1)); rw [ht0, ht1]; exact hu_star i hi)
        · exact hnot_g _ _ (by change H.Adj (σ (τ 0)) (σ (τ 2)); rw [ht0, ht2]; exact hu_star k₁ hk₁)
        · exact hnot_g _ _ (by change H.Adj (σ (τ 0)) (σ (τ 3)); rw [ht0, ht3]; exact hu_star k₂ hk₂)
        · exact hnot_g _ _ (by change H.Adj (σ (τ 1)) (σ (τ 4)); rw [ht1, ht4]; exact hij)
    · -- No extra edge touches {1, 2, 3}: H embeds into K_{1,3} + K_2!
      push Not at hextra
      refine not_half_of_comp_embeds es6StarK2 σ ?_ dp6_stark2_gt hhalf
      intro p q hpq hna
      have hpqH : H.Adj (σ p) (σ q) := (hH_adj _ _).mpr ⟨fun h => hpq (σ.injective h), hna⟩
      rcases fin6_cases_eq p with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases fin6_cases_eq q with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try exact (hpq rfl).elim
      all_goals try decide
      all_goals (
        try (exfalso; exact hextra 1 (by decide) _ (by decide) hpqH)
        try (exfalso; exact hextra 2 (by decide) _ (by decide) hpqH)
        try (exfalso; exact hextra 3 (by decide) _ (by decide) hpqH)
        try (exfalso; exact hextra 1 (by decide) _ (by decide) hpqH.symm)
        try (exfalso; exact hextra 2 (by decide) _ (by decide) hpqH.symm)
        try (exfalso; exact hextra 3 (by decide) _ (by decide) hpqH.symm))
      · rw [h0, h4] at hpqH
        have hm := (mem_neighborFinset H u x).mpr hpqH; rw [hNu] at hm; simp [hxnot] at hm
      · rw [h0, h5] at hpqH
        have hm := (mem_neighborFinset H u y).mpr hpqH; rw [hNu] at hm; simp [hynot] at hm
      · rw [h0, h4] at hpqH
        have hm := (mem_neighborFinset H u x).mpr hpqH.symm; rw [hNu] at hm; simp [hxnot] at hm
      · rw [h0, h5] at hpqH
        have hm := (mem_neighborFinset H u y).mpr hpqH.symm; rw [hNu] at hm; simp [hynot] at hm
  · -- Case 2: Δ(H) ≤ 2! Split on |E(H)| ≤ 4 vs |E(H)| ≥ 5.
    push Not at hdeg3
    have hΔ2 : ∀ v : Fin 6, @SimpleGraph.degree (Fin 6) H v
        (@Subtype.fintype _ _ (fun _ => Classical.propDecidable _) _) ≤ 2 := fun v => by
      have h1 : H.degree v ≤ 2 := by have := hH_deg v; have := hdeg3 v; omega
      rwa [degree_inst_eq H v _ _] at h1
    by_cases he4 : H.edgeSet.ncard ≤ 4
    · obtain ⟨H', hHH', hΔ', he'⟩ := extend_maxDeg_le_two H hΔ2 he4
      have hfrom : ∀ σ : Equiv.Perm (Fin 6), ∀ es : List (Fin 6 × Fin 6),
          (∀ u v, H'.Adj (σ u) (σ v) →
            (es.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)) = true) →
          (2 ^ edgeMaskCount 6 (compAdjBool 6 es) (2 ^ 6 - 1) <
            2 * dpConnCount 6 (compAdjBool 6 es)) → False := by
        intro σ es himp hgt
        refine not_half_of_comp_embeds es σ (fun u v huv hna => ?_) hgt hhalf
        exact himp u v (hHH' ((hH_adj _ _).mpr ⟨fun h => huv (σ.injective h), hna⟩))
      rcases classify_maxDeg2_edges4 H' hΔ' he' with
        ⟨σ, h⟩ | ⟨σ, h⟩ | ⟨σ, h⟩ | ⟨σ, h⟩ | ⟨σ, h⟩
      · exact hfrom σ es6C4 h dp6_c4_gt
      · exact hfrom σ es6P5 h dp6_p5_gt
      · exact hfrom σ es6C3K2 h dp6_c3k2_gt
      · exact hfrom σ es6P3P3 h dp6_p3p3_gt
      · exact hfrom σ es6P4K2 h dp6_p4k2_gt
    · obtain ⟨H', hH'H, hΔ', he'⟩ := trim_edges_to_five H hΔ2 (by omega)
      have hfrom : ∀ σ : Equiv.Perm (Fin 6), ∀ es : List (Fin 6 × Fin 6),
          (∀ e ∈ es, H'.Adj (σ e.1) (σ e.2)) →
          (2 * dpConnCount 6 (compAdjBool 6 es) <
            2 ^ edgeMaskCount 6 (compAdjBool 6 es) (2 ^ 6 - 1)) → False := by
        intro σ es hsub hlt
        refine not_half_of_comp_contains es σ (fun e he => ?_) hlt hhalf
        exact ((hH_adj _ _).mp (hH'H (hsub e he))).2
      rcases classify_maxDeg2_edges5 H' hΔ' he' with
        ⟨σ, h⟩ | ⟨σ, h⟩ | ⟨σ, h⟩ | ⟨σ, h⟩
      · exact hfrom σ es6C5 h dp6_c5_lt
      · exact hfrom σ es6C4K2 h dp6_c4k2_lt
      · exact hfrom σ es6P6 h dp6_p6_lt
      · exact hfrom σ es6C3P3 h dp6_c3p3_lt

end OMA.S_half_connected_spanning_subgraphs.EdgeTransitiveSmall
