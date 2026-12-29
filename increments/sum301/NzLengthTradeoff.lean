import ResidueSparsity

/-!
# Unconditional `v10`-vs-`avg_nz`-vs-`nzDeficit` uncertainty laws on OEIS A301743
Liuning Peng (@Magicalliuning), with Antigravity (2026-12-30).
Does not modify any previously verified module.

Combines sparse-digit combinatorics, `ParentChain.greedy_maxZeroRun_le_sup_v10`,
`ExactFlow.exact_nz_conservation_law`, and `LengthVariation.queue_len_le_n_add_drops`
to prove sharp unconditional uncertainty principles on OEIS A301743:

1. **Universal sparse-digit counting (`card_range_pow_ten_nz_le`,
   `card_nz_le_and_maxZeroRun_le`)**:
   For all `L, k : ℕ`,
   `#({x < 10^L | nz x ≤ k}) ≤ min ((9 * L + 1) ^ k) (10 ^ L)`.
   Combined with `|D x| ≤ nz x * (maxZeroRun (D x) + 1)`, any finite set `S` with
   `nz x ≤ k` and `maxZeroRun (D x) ≤ V` has
   `S.card ≤ min ((9 * k * (V + 1) + 1) ^ k) (10 ^ (k * (V + 1)))`.
2. **Unconditional low-`nz` count ceiling & `avg_nz` × `sup_v10` power law
   (`greedy_low_nz_card_le`, `greedy_sum_nz_ge_of_low_cutoff`,
   `greedy_avg_nz_v10_uncertainty`)**:
   Letting `V_n = sup_{j < n} v10 (a j)`, unconditionally on OEIS A301743:
   - `#({i ∈ [6, n) | nz (a i) ≤ k}) ≤ min ((9 * k * (V_n + 1) + 1) ^ k) (10 ^ (k * (V_n + 1)))`;
   - If `∑_{i < n} nz (a i) ≤ K * n` (`K ≥ 1`), then
     `n ≤ 12 + 2 * (18 * K * (V_n + 1) + 1) ^ (2 * K)` (forcing polynomial `v10` growth!).
3. **Bounded and sub-polynomial `v10` consequences (`greedy_bounded_v10_forces_nz_tendsto_top`,
   `greedy_bounded_v10_forces_log_sum_nz`, `greedy_subpoly_v10_forces_superlinear_nz`)**:
   - Bounded `v10` forces `nz (a n) → ∞` (every fixed `k` occurs only finitely often) and
     explicit logarithmic average growth `∑_{i < n} nz (a i) ≥ (k/2) · n` past `2·10^(k(B+1))+12`.
   - Merely sub-polynomial `v10` (`∀ d C, eventually C * (v10 (a n) + 1)^d < n`) already forces
     the average nonzero-digit count `(∑_{i < n} nz (a i)) / n → ∞`.
4. **Coupling with `ExactFlow` & `LengthVariation` (`greedy_queue_add_deficit_uncertainty`,
   `greedy_subpoly_v10_forces_superlinear_queue_or_deficit`,
   `greedy_subpoly_v10_and_linear_queue_forces_superlinear_deficit`,
   `greedy_subpoly_v10_and_bounded_avg_drops_forces_superlinear_deficit`,
   `greedy_bounded_v10_and_linear_queue_forces_log_deficit`)**:
   Under sub-polynomial `v10`, either the queue nonzero weight `nz r_n` or the cumulative
   addition-collision deficit `∑_{i < n} nzDeficit (a i) (a (i+1))` is super-linear (`ω(n)`).
   In particular, under sub-polynomial `v10` and linear queue length (or bounded average
   length drops), the per-step addition-collision deficit
   `(zeroCarries + noCarryOverlap + carryContinueOverlap + carryAbsorbs)(a i, a (i+1))`
   has diverging Cesàro average!
-/

namespace Sum301.NzLengthTradeoff

open OMA.S_oeis_a301743 Sum301.Crossings Sum301.ZeroCost Sum301.Lookahead
open Sum301.QueueCarry Sum301.NonzeroFlow Sum301.QueueBounds Sum301.UnboundedSig
open Sum301.PolyLength Sum301.DivisorSparsity Sum301.ZeroCarries Sum301.ExactFlow
open Sum301.ParentChain Sum301.LengthVariation Sum301.ResidueSparsity Sum301.Transport
open scoped Classical

private theorem nz_ten_mul_add {q d : ℕ} (hd1 : 1 ≤ d) (hd10 : d < 10) :
    nz (10 * q + d) = nz q + 1 := by
  have hpos : 0 < 10 * q + d := by omega
  have hdig := Nat.digits_def' (by decide : 1 < 10) hpos
  have hmod : (10 * q + d) % 10 = d := by omega
  have hdiv : (10 * q + d) / 10 = q := by omega
  rw [hmod, hdiv] at hdig
  unfold nz
  rw [hdig, List.filter_cons, if_pos (decide_eq_true (show d ≠ 0 by omega)), List.length_cons]

private theorem pow_add_nine_ge (a k : ℕ) :
    a ^ (k + 1) + 9 * a ^ k ≤ (a + 9) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : a * (a ^ (k + 1) + 9 * a ^ k) ≤ a * (a + 9) ^ (k + 1) :=
      Nat.mul_le_mul_left a ih
    have h2 : 9 * a ^ (k + 1) ≤ 9 * (a + 9) ^ (k + 1) :=
      Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left (by omega) _)
    calc
      a ^ (k + 2) + 9 * a ^ (k + 1)
          = a * a ^ (k + 1) + 9 * a ^ (k + 1) := by ring
      _ ≤ a * (a ^ (k + 1) + 9 * a ^ k) + 9 * a ^ (k + 1) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left a (Nat.le_add_right _ _)) _
      _ ≤ a * (a + 9) ^ (k + 1) + 9 * (a + 9) ^ (k + 1) := Nat.add_le_add h1 h2
      _ = (a + 9) ^ (k + 2) := by ring

theorem card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  · rw [Finset.disjoint_filter]
    intro x _ hp hnp
    exact hnp hp

private theorem D_head_ne_zero (x : ℕ) (d : ℕ) (s : List ℕ) (h : D x = d :: s) : d ≠ 0 := by
  by_cases hx : x = 0
  · subst hx; simp [D] at h
  · have hne : Nat.digits 10 x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hx
    have hlast := Nat.getLast_digit_ne_zero 10 hx
    rw [List.getLast_eq_head_reverse hne] at hlast
    have hhead : (D x).head (List.reverse_ne_nil_iff.mpr hne) = d := by
      simp [h]
    change (D x).head (List.reverse_ne_nil_iff.mpr hne) ≠ 0 at hlast
    rw [hhead] at hlast
    exact hlast

/-! ### Part 1: Universal sparse-digit counting and `maxZeroRun` / `nz` length bounds -/

/-- For every `x : ℕ`, `(D x).length ≤ nz x * (maxZeroRun (D x) + 1)`. -/
theorem len_le_nz_mul_maxZeroRun_succ (x : ℕ) :
    (D x).length ≤ nz x * (maxZeroRun (D x) + 1) := by
  rw [nz_eq_D]
  exact length_le_nz_mul_maxZeroRun_succ (D x) (D_head_ne_zero x)

/-- Universal sparse-digit count bound: for all `L, k : ℕ`,
`#({x < 10^L | nz x ≤ k}) ≤ (9 * L + 1) ^ k`. -/
theorem card_range_pow_ten_nz_le (L k : ℕ) :
    ((Finset.range (10 ^ L)).filter (fun x => nz x ≤ k)).card ≤ (9 * L + 1) ^ k := by
  induction L generalizing k with
  | zero =>
    have hle : ((Finset.range (10 ^ 0)).filter (fun x => nz x ≤ k)).card ≤ (Finset.range 1).card :=
      Finset.card_filter_le _ _
    simp at hle ⊢
    exact hle
  | succ L ih =>
    cases k with
    | zero =>
      have hsub : (Finset.range (10 ^ (L + 1))).filter (fun x => nz x ≤ 0) ⊆ {0} := by
        intro x hx
        have hnz : nz x ≤ 0 := (Finset.mem_filter.mp hx).2
        have hx0 : x = 0 := by
          by_contra hne
          have := nz_pos (Nat.pos_of_ne_zero hne)
          omega
        simp [hx0]
      exact (Finset.card_le_card hsub).trans (by simp)
    | succ k =>
      let S := (Finset.range (10 ^ (L + 1))).filter (fun x => nz x ≤ k + 1)
      let S0 := S.filter (fun x => x % 10 = 0)
      let S1 := S.filter (fun x => x % 10 ≠ 0)
      have hsplit : S0.card + S1.card = S.card :=
        card_filter_add_not S (fun x => x % 10 = 0)
      let T0 := (Finset.range (10 ^ L)).filter (fun q => nz q ≤ k + 1)
      have hS0 : S0.card ≤ T0.card := by
        have hsub : S0.image (fun x => x / 10) ⊆ T0 := by
          intro q hq
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
          obtain ⟨hxS, hmod⟩ := Finset.mem_filter.mp hx
          obtain ⟨hx_rng, hnz⟩ := Finset.mem_filter.mp hxS
          have hx_lt : x < 10 ^ L * 10 := by
            simpa [pow_succ] using Finset.mem_range.mp hx_rng
          have hq_lt : x / 10 < 10 ^ L := (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr hx_lt
          have hxeq : x = 10 * (x / 10) := by omega
          have hnzq : nz (x / 10) ≤ k + 1 := by
            rw [← nz_mul_ten (x / 10), ← hxeq]; exact hnz
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq_lt, hnzq⟩
        have hinj : Set.InjOn (fun x => x / 10) ↑S0 := by
          intro x hx y hy hxy
          dsimp only at hxy
          have hx0 : x % 10 = 0 := (Finset.mem_filter.mp hx).2
          have hy0 : y % 10 = 0 := (Finset.mem_filter.mp hy).2
          omega
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card hsub
      let T1 := ((Finset.range (10 ^ L)).filter (fun q => nz q ≤ k)) ×ˢ Finset.Ico 1 10
      have hS1 : S1.card ≤ T1.card := by
        have hsub : S1.image (fun x => (x / 10, x % 10)) ⊆ T1 := by
          intro z hz
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨hxS, hmod⟩ := Finset.mem_filter.mp hx
          obtain ⟨hx_rng, hnz⟩ := Finset.mem_filter.mp hxS
          have hx_lt : x < 10 ^ L * 10 := by
            simpa [pow_succ] using Finset.mem_range.mp hx_rng
          have hq_lt : x / 10 < 10 ^ L := (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr hx_lt
          have hd1 : 1 ≤ x % 10 := by omega
          have hd10 : x % 10 < 10 := Nat.mod_lt x (by decide)
          have hxeq : x = 10 * (x / 10) + x % 10 := by omega
          have hnzq : nz (x / 10) ≤ k := by
            have hstep := nz_ten_mul_add (q := x / 10) hd1 hd10
            rw [← hxeq] at hstep
            omega
          exact Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq_lt, hnzq⟩,
             Finset.mem_Ico.mpr ⟨hd1, hd10⟩⟩
        have hinj : Set.InjOn (fun x => (x / 10, x % 10)) ↑S1 := by
          intro x _ y _ hxy
          have h1 : x / 10 = y / 10 := congrArg Prod.fst hxy
          have h2 : x % 10 = y % 10 := congrArg Prod.snd hxy
          omega
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card hsub
      have hT0 : T0.card ≤ (9 * L + 1) ^ (k + 1) := ih (k + 1)
      have hT1 : T1.card ≤ 9 * (9 * L + 1) ^ k := by
        dsimp only [T1]
        rw [Finset.card_product, Nat.card_Ico]
        have hih := ih k
        have h9 : 10 - 1 = 9 := by decide
        rw [h9, Nat.mul_comm]
        exact Nat.mul_le_mul_left 9 hih
      have hpow := pow_add_nine_ge (9 * L + 1) k
      have hbase : 9 * L + 1 + 9 = 9 * (L + 1) + 1 := by omega
      rw [hbase] at hpow
      change S.card ≤ (9 * (L + 1) + 1) ^ (k + 1)
      omega

/-- Combined sparse-digit and trivial-range bound: for all `L, k : ℕ`,
`#({x < 10^L | nz x ≤ k}) ≤ min ((9 * L + 1) ^ k) (10 ^ L)`. -/
theorem card_range_pow_ten_nz_le_min (L k : ℕ) :
    ((Finset.range (10 ^ L)).filter (fun x => nz x ≤ k)).card ≤
      min ((9 * L + 1) ^ k) (10 ^ L) := by
  refine le_min (card_range_pow_ten_nz_le L k) ?_
  calc
    ((Finset.range (10 ^ L)).filter (fun x => nz x ≤ k)).card
        ≤ (Finset.range (10 ^ L)).card := Finset.card_filter_le _ _
    _ = 10 ^ L := Finset.card_range _

/-- Any finite set of integers with `nz x ≤ k` and `maxZeroRun (D x) ≤ V` has cardinality
at most `min ((9 * (k * (V + 1)) + 1) ^ k) (10 ^ (k * (V + 1)))`. -/
theorem card_nz_le_and_maxZeroRun_le {k V : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, nz x ≤ k ∧ maxZeroRun (D x) ≤ V) :
    S.card ≤ min ((9 * (k * (V + 1)) + 1) ^ k) (10 ^ (k * (V + 1))) := by
  let L := k * (V + 1)
  have hsub : S ⊆ (Finset.range (10 ^ L)).filter (fun x => nz x ≤ k) := by
    intro x hx
    obtain ⟨hnz, hzr⟩ := hS x hx
    have hlen : (D x).length ≤ L :=
      (len_le_nz_mul_maxZeroRun_succ x).trans (Nat.mul_le_mul hnz (by omega))
    have hx_lt : x < 10 ^ L := by
      have hdig : (Nat.digits 10 x).length ≤ L := by
        simpa [D, List.length_reverse] using hlen
      exact (Nat.digits_length_le_iff (by decide : 1 < 10) x).mp hdig
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx_lt, hnz⟩
  exact (Finset.card_le_card hsub).trans (card_range_pow_ten_nz_le_min L k)

/-! ### Part 2: Unconditional low-`nz` ceiling and `avg_nz` × `sup_v10` uncertainty on A301743 -/

/-- **Unconditional low-`nz` count ceiling on OEIS A301743**:
letting `V_n = sup_{j < n} v10 (a j)`, for all `n, k : ℕ`,
`#({i ∈ [6, n) | nz (a i) ≤ k}) ≤ min ((9 * (k * (V_n + 1)) + 1) ^ k) (10 ^ (k * (V_n + 1)))`. -/
theorem greedy_low_nz_card_le {a : ℕ → ℕ} (ha : IsLexEarliest a) (n k : ℕ) :
    ((Finset.Ico 6 n).filter (fun i => nz (a i) ≤ k)).card ≤
      min ((9 * (k * ((Finset.range n).sup (fun j => v10 (a j)) + 1)) + 1) ^ k)
          (10 ^ (k * ((Finset.range n).sup (fun j => v10 (a j)) + 1))) := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  let I := (Finset.Ico 6 n).filter (fun i => nz (a i) ≤ k)
  let V := (Finset.range n).sup (fun j => v10 (a j))
  have hinj : Set.InjOn a ↑I := fun i _ j _ hij => hv.2.1 hij
  have hcard : I.card = (I.image a).card := (Finset.card_image_of_injOn hinj).symm
  rw [hcard]
  apply card_nz_le_and_maxZeroRun_le (k := k) (V := V)
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hi_ico, hnz⟩ := Finset.mem_filter.mp hi
  obtain ⟨hi6, hin⟩ := Finset.mem_Ico.mp hi_ico
  refine ⟨hnz, (greedy_maxZeroRun_le_sup_v10 ha i hi6).trans ?_⟩
  apply Finset.sup_le
  intro j hj
  have hjn : j < n := by have := Finset.mem_range.mp hj; omega
  exact Finset.le_sup (f := fun j => v10 (a j)) (Finset.mem_range.mpr hjn)

/-- **Unconditional cumulative `nz` lower bound from any cutoff `k` and `sup v10`**:
for all `n, k : ℕ`,
`(k + 1) * (n - 6 - min ((9 * (k * (V_n + 1)) + 1) ^ k) (10 ^ (k * (V_n + 1)))) ≤ ∑_{i < n} nz (a i)`. -/
theorem greedy_sum_nz_ge_of_low_cutoff {a : ℕ → ℕ} (ha : IsLexEarliest a) (n k : ℕ) :
    (k + 1) *
      (n - 6 -
        min ((9 * (k * ((Finset.range n).sup (fun j => v10 (a j)) + 1)) + 1) ^ k)
            (10 ^ (k * ((Finset.range n).sup (fun j => v10 (a j)) + 1)))) ≤
      ∑ i ∈ Finset.range n, nz (a i) := by
  let Low := (Finset.Ico 6 n).filter (fun i => nz (a i) ≤ k)
  let High := (Finset.Ico 6 n).filter (fun i => ¬ nz (a i) ≤ k)
  have hsplit : Low.card + High.card = (Finset.Ico 6 n).card :=
    card_filter_add_not (Finset.Ico 6 n) (fun i => nz (a i) ≤ k)
  have hlow := greedy_low_nz_card_le ha n k
  change Low.card ≤ _ at hlow
  have hico : (Finset.Ico 6 n).card = n - 6 := Nat.card_Ico 6 n
  have hhigh_ge : n - 6 -
      min ((9 * (k * ((Finset.range n).sup (fun j => v10 (a j)) + 1)) + 1) ^ k)
          (10 ^ (k * ((Finset.range n).sup (fun j => v10 (a j)) + 1))) ≤ High.card := by
    omega
  have hsub : High ⊆ Finset.range n := fun i hi =>
    Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).2
  have hsum_ge : High.card * (k + 1) ≤ ∑ i ∈ High, nz (a i) := by
    calc
      High.card * (k + 1) = ∑ _i ∈ High, (k + 1) := by simp
      _ ≤ ∑ i ∈ High, nz (a i) := by
        apply Finset.sum_le_sum
        intro i hi
        have hgt := (Finset.mem_filter.mp hi).2
        omega
  calc
    (k + 1) *
        (n - 6 -
          min ((9 * (k * ((Finset.range n).sup (fun j => v10 (a j)) + 1)) + 1) ^ k)
              (10 ^ (k * ((Finset.range n).sup (fun j => v10 (a j)) + 1))))
        ≤ (k + 1) * High.card := Nat.mul_le_mul_left (k + 1) hhigh_ge
    _ = High.card * (k + 1) := Nat.mul_comm _ _
    _ ≤ ∑ i ∈ High, nz (a i) := hsum_ge
    _ ≤ ∑ i ∈ Finset.range n, nz (a i) := Finset.sum_le_sum_of_subset hsub

/-- **Unconditional `avg_nz` × `sup_v10` power-law uncertainty principle on OEIS A301743**:
if `∑_{i < n} nz (a i) ≤ K * n` (`K ≥ 1`), then
`n ≤ 12 + 2 * (18 * K * (sup_{j < n} v10 (a j) + 1) + 1) ^ (2 * K)`.
In particular, bounded average `nz` forces polynomial growth `v10 ≥ Ω(n^(1/(2K)))`. -/
theorem greedy_avg_nz_v10_uncertainty {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {n K : ℕ} (hK : 1 ≤ K) (havg : ∑ i ∈ Finset.range n, nz (a i) ≤ K * n) :
    n ≤ 12 + 2 * (18 * K * ((Finset.range n).sup (fun j => v10 (a j)) + 1) + 1) ^ (2 * K) := by
  let V := (Finset.range n).sup (fun j => v10 (a j))
  let M := (18 * K * (V + 1) + 1) ^ (2 * K)
  have hlow := greedy_sum_nz_ge_of_low_cutoff ha n (2 * K)
  have hmin : min ((9 * (2 * K * (V + 1)) + 1) ^ (2 * K)) (10 ^ (2 * K * (V + 1))) ≤ M := by
    have hmul : 9 * (2 * K * (V + 1)) + 1 = 18 * K * (V + 1) + 1 := by ring
    exact (min_le_left _ _).trans (by rw [hmul])
  have hge : (2 * K + 1) * (n - 6 - M) ≤ K * n := by
    refine le_trans (Nat.mul_le_mul_left (2 * K + 1) ?_) (hlow.trans havg)
    exact Nat.sub_le_sub_left hmin (n - 6)
  by_contra! hgt
  change 12 + 2 * M < n at hgt
  have h2 : n + 1 ≤ 2 * (n - 6 - M) := by omega
  have h1 : 2 * (K * n) < 2 * ((2 * K + 1) * (n - 6 - M)) := by nlinarith
  omega

/-- Pointwise sub-polynomial growth of a sequence `f : ℕ → ℕ` automatically upgrades to
sub-polynomial growth of its running supremum `(Finset.range n).sup f`. -/
theorem subpoly_pointwise_implies_sup {f : ℕ → ℕ}
    (hf : ∀ d ≥ 1, ∀ C ≥ 1, ∃ N₀, ∀ n ≥ N₀, C * (f n + 1) ^ d < n) :
    ∀ d ≥ 1, ∀ C ≥ 1, ∃ N₀, ∀ n ≥ N₀,
      C * ((Finset.range n).sup f + 1) ^ d < n := by
  intro d hd C hC
  obtain ⟨N₁, hN₁⟩ := hf d hd C hC
  let M := (Finset.range N₁).sup f
  refine ⟨max (max N₁ 1) (C * (M + 1) ^ d + 1), fun n hn => ?_⟩
  have hN1_le : N₁ ≤ n := (le_max_left N₁ 1).trans ((le_max_left _ _).trans hn)
  have hM_lt : C * (M + 1) ^ d < n := by
    have := (le_max_right (max N₁ 1) (C * (M + 1) ^ d + 1)).trans hn
    omega
  let V := (Finset.range n).sup f
  by_cases hVM : V ≤ M
  · exact (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) d)).trans_lt hM_lt
  · have hVpos : 1 ≤ V := by omega
    have hnot : ¬ (Finset.range n).sup f ≤ V - 1 := by change ¬ V ≤ V - 1; omega
    have hex : ∃ j ∈ Finset.range n, V ≤ f j := by
      by_contra! hall
      exact hnot (Finset.sup_le fun j hj => by have := hall j hj; omega)
    obtain ⟨j, hj_rng, hVj⟩ := hex
    have hjn : j < n := Finset.mem_range.mp hj_rng
    have hj_ge : N₁ ≤ j := by
      by_contra! hj_lt
      have hleM : f j ≤ M := Finset.le_sup (f := f) (Finset.mem_range.mpr hj_lt)
      omega
    have hj_bound := hN₁ j hj_ge
    exact (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) d)).trans_lt (hj_bound.trans hjn)

/-- **Bounded `v10` forces `nz (a n) → ∞`**:
if `∀ n, v10 (a n) ≤ B`, then every fixed nonzero-digit count `k` occurs only finitely often. -/
theorem greedy_bounded_v10_forces_nz_tendsto_top {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (hbdd : ∃ B, ∀ n, v10 (a n) ≤ B) :
    ∀ k, ∃ N, ∀ n ≥ N, k < nz (a n) := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  obtain ⟨B, hB⟩ := (greedy_bounded_v10_iff_bounded_maxZeroRun ha).mp hbdd
  intro k
  let L := k * (B + 1)
  let T := (Finset.range (10 ^ L)).filter (fun x => ∃ i, a i = x)
  let pre := T.image (fun x => if h : ∃ i, a i = x then Classical.choose h else 0)
  refine ⟨pre.sup id + 1, fun n hn => ?_⟩
  by_contra! hle
  have hlen : (D (a n)).length ≤ L :=
    (len_le_nz_mul_maxZeroRun_succ (a n)).trans (Nat.mul_le_mul hle (by have := hB n; omega))
  have han_lt : a n < 10 ^ L := by
    have hdig : (Nat.digits 10 (a n)).length ≤ L := by
      simpa [D, List.length_reverse] using hlen
    exact (Nat.digits_length_le_iff (by decide : 1 < 10) (a n)).mp hdig
  have hmemT : a n ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr han_lt, ⟨n, rfl⟩⟩
  have hmemPre : n ∈ pre := by
    refine Finset.mem_image.mpr ⟨a n, hmemT, ?_⟩
    rw [dif_pos ⟨n, rfl⟩]
    exact hv.2.1 (Classical.choose_spec (⟨n, rfl⟩ : ∃ i, a i = a n))
  have hle_sup : n ≤ pre.sup id := Finset.le_sup (f := id) hmemPre
  omega

/-- **Bounded `v10` forces explicit logarithmic Cesàro growth of `nz (a i)`**:
if `∀ n, v10 (a n) ≤ B`, then for every `k ≥ 1` and every `n ≥ 12 + 2 * 10 ^ (k * (B + 1))`,
`k * n ≤ 2 * ∑_{i < n} nz (a i)`. -/
theorem greedy_bounded_v10_forces_log_sum_nz {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {B : ℕ} (hB : ∀ n, v10 (a n) ≤ B) {k n : ℕ}
    (hn : 12 + 2 * 10 ^ (k * (B + 1)) ≤ n) :
    k * n ≤ 2 * ∑ i ∈ Finset.range n, nz (a i) := by
  have hV : (Finset.range n).sup (fun j => v10 (a j)) ≤ B :=
    Finset.sup_le fun j _ => hB j
  have hlow := greedy_sum_nz_ge_of_low_cutoff ha n k
  have hmin : min ((9 * (k * ((Finset.range n).sup (fun j => v10 (a j)) + 1)) + 1) ^ k)
      (10 ^ (k * ((Finset.range n).sup (fun j => v10 (a j)) + 1))) ≤ 10 ^ (k * (B + 1)) := by
    refine (min_le_right _ _).trans ?_
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left k (by omega))
  have hge : (k + 1) * (n - 6 - 10 ^ (k * (B + 1))) ≤ ∑ i ∈ Finset.range n, nz (a i) := by
    refine le_trans (Nat.mul_le_mul_left (k + 1) ?_) hlow
    exact Nat.sub_le_sub_left hmin (n - 6)
  have hhalf : n ≤ 2 * (n - 6 - 10 ^ (k * (B + 1))) := by omega
  calc
    k * n ≤ k * (2 * (n - 6 - 10 ^ (k * (B + 1)))) := Nat.mul_le_mul_left k hhalf
    _ = 2 * (k * (n - 6 - 10 ^ (k * (B + 1)))) := by ring
    _ ≤ 2 * ((k + 1) * (n - 6 - 10 ^ (k * (B + 1)))) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (by omega))
    _ ≤ 2 * ∑ i ∈ Finset.range n, nz (a i) := Nat.mul_le_mul_left 2 hge

/-- **Sub-polynomial `v10` forces diverging average `nz` (`∑_{i < n} nz (a i) = ω(n)`)**:
if `v10 (a n) = o(n^ε)` for every `ε > 0`, then for every `K : ℕ`, eventually
`K * n < ∑_{i < n} nz (a i)`. -/
theorem greedy_subpoly_v10_forces_superlinear_nz {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (hsub : ∀ d ≥ 1, ∀ C ≥ 1, ∃ N₀, ∀ n ≥ N₀, C * (v10 (a n) + 1) ^ d < n) :
    ∀ K, ∃ N₀, ∀ n ≥ N₀, K * n < ∑ i ∈ Finset.range n, nz (a i) := by
  have hsup := subpoly_pointwise_implies_sup hsub
  intro K
  let K' := max K 1
  have hK' : 1 ≤ K' := le_max_right K 1
  let C := 4 * (19 * K') ^ (2 * K')
  have hC : 1 ≤ C := by
    have : 1 ≤ (19 * K') ^ (2 * K') := Nat.one_le_pow _ _ (by omega)
    omega
  obtain ⟨N₁, hN₁⟩ := hsup (2 * K') (by omega) C hC
  refine ⟨max N₁ 25, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left N₁ 25).trans hn
  have hn25 : 25 ≤ n := (le_max_right N₁ 25).trans hn
  by_contra! hle
  have hle' : ∑ i ∈ Finset.range n, nz (a i) ≤ K' * n :=
    hle.trans (Nat.mul_le_mul_right n (le_max_left K 1))
  have hunc := greedy_avg_nz_v10_uncertainty ha hK' hle'
  let V := (Finset.range n).sup (fun j => v10 (a j))
  have hbase : 18 * K' * (V + 1) + 1 ≤ 19 * K' * (V + 1) := by nlinarith
  have hpow_le : (18 * K' * (V + 1) + 1) ^ (2 * K') ≤ (19 * K') ^ (2 * K') * (V + 1) ^ (2 * K') := by
    calc
      (18 * K' * (V + 1) + 1) ^ (2 * K')
          ≤ (19 * K' * (V + 1)) ^ (2 * K') := Nat.pow_le_pow_left hbase (2 * K')
      _ = (19 * K') ^ (2 * K') * (V + 1) ^ (2 * K') := mul_pow _ _ _
  have hlt := hN₁ n hn1
  have h2M : 2 * (18 * K' * (V + 1) + 1) ^ (2 * K') * 2 < n := by
    calc
      2 * (18 * K' * (V + 1) + 1) ^ (2 * K') * 2
          = 4 * (18 * K' * (V + 1) + 1) ^ (2 * K') := by ring
      _ ≤ 4 * ((19 * K') ^ (2 * K') * (V + 1) ^ (2 * K')) := Nat.mul_le_mul_left 4 hpow_le
      _ = C * (V + 1) ^ (2 * K') := by dsimp only [C]; ring
      _ < n := hlt
  change n ≤ 12 + 2 * (18 * K' * (V + 1) + 1) ^ (2 * K') at hunc
  omega

/-! ### Part 3: Coupling with `ExactFlow` & `LengthVariation` -/

/-- Exact identity expressing `∑_{i < n} nz (a i)` in terms of the queue nonzero weight `nz r`
and cumulative addition-collision deficit `∑_{i < n} nzDeficit (a i) (a (i+1))`. -/
theorem greedy_sum_nz_eq_queue_add_deficit_add_one {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {n r : ℕ} (hn : 11 ≤ n) (lag : Lag a (n + 1) r) :
    ∑ i ∈ Finset.range n, nz (a i) =
      1 + nz r + ∑ i ∈ Finset.range n, nzDeficit (a i) (a (i + 1)) := by
  have ha0 : a 0 = 1 := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).2
  have hnz0 : nz (a 0) = 1 := by rw [ha0]; decide
  have hrng : Finset.range n = insert 0 (Finset.Ico 1 n) := by
    ext x; simp; omega
  have h0not : (0 : ℕ) ∉ Finset.Ico 1 n := by simp
  have hsplit : ∑ i ∈ Finset.range n, nz (a i) = 1 + ∑ i ∈ Finset.Ico 1 n, nz (a i) := by
    rw [hrng, Finset.sum_insert h0not, hnz0]
  have hcons := queue_nz_conservation ha hn lag
  omega

/-- **Unconditional cumulative `nz` ceiling from length drops and addition-collision deficit**:
for every `n ≥ 11`,
`∑_{i < n} nz (a i) ≤ n + ∑_{i < n} lenDrop (a i) (a (i+1)) + ∑_{i < n} nzDeficit (a i) (a (i+1))`. -/
theorem greedy_drops_add_deficit_add_n_ge_sum_nz {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {n : ℕ} (hn : 11 ≤ n) :
    ∑ i ∈ Finset.range n, nz (a i) ≤
      n + (∑ i ∈ Finset.range n, lenDrop (a i) (a (i + 1))) +
        ∑ i ∈ Finset.range n, nzDeficit (a i) (a (i + 1)) := by
  obtain ⟨r, lag, _, _, _⟩ := (actual_queue ha).1.2 n hn
  have heq := greedy_sum_nz_eq_queue_add_deficit_add_one ha hn lag
  have hnz_le_len : nz r ≤ (D r).length := by
    have := zeros_add_nz_eq_len r; omega
  have hq := queue_len_le_n_add_drops ha hn lag
  omega

/-- **Unconditional four-way uncertainty law (`queue + deficit` vs `sup_v10`)**:
for any `n ≥ 11`, `Lag a (n + 1) r`, and `K ≥ 1`, if
`1 + nz r + ∑_{i < n} nzDeficit (a i) (a (i+1)) ≤ K * n`, then
`n ≤ 12 + 2 * (18 * K * (sup_{j < n} v10 (a j) + 1) + 1) ^ (2 * K)`. -/
theorem greedy_queue_add_deficit_uncertainty {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {n r K : ℕ} (hn : 11 ≤ n) (lag : Lag a (n + 1) r) (hK : 1 ≤ K)
    (hbd : 1 + nz r + ∑ i ∈ Finset.range n, nzDeficit (a i) (a (i + 1)) ≤ K * n) :
    n ≤ 12 + 2 * (18 * K * ((Finset.range n).sup (fun j => v10 (a j)) + 1) + 1) ^ (2 * K) := by
  have heq := greedy_sum_nz_eq_queue_add_deficit_add_one ha hn lag
  exact greedy_avg_nz_v10_uncertainty ha hK (by omega)

/-- **Sub-polynomial `v10` forces super-linear `nz r + ∑ nzDeficit`**:
under sub-polynomial `v10`, for every `K : ℕ`, eventually for all `n ≥ N₀` and `Lag a (n + 1) r`,
`K * n < nz r + ∑_{i < n} nzDeficit (a i) (a (i+1))`. -/
theorem greedy_subpoly_v10_forces_superlinear_queue_or_deficit {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (hsub : ∀ d ≥ 1, ∀ C ≥ 1, ∃ N₀, ∀ n ≥ N₀, C * (v10 (a n) + 1) ^ d < n) :
    ∀ K, ∃ N₀, ∀ n ≥ N₀, ∀ r, Lag a (n + 1) r →
      K * n < nz r + ∑ i ∈ Finset.range n, nzDeficit (a i) (a (i + 1)) := by
  intro K
  obtain ⟨N₁, hN₁⟩ := greedy_subpoly_v10_forces_superlinear_nz ha hsub (K + 1)
  refine ⟨max N₁ 11, fun n hn r lag => ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left N₁ 11).trans hn
  have hn11 : 11 ≤ n := (le_max_right N₁ 11).trans hn
  have hgt := hN₁ n hn1
  have heq := greedy_sum_nz_eq_queue_add_deficit_add_one ha hn11 lag
  have hmul : (K + 1) * n = K * n + n := by ring
  omega

/-- **Sub-polynomial `v10` + linear queue length forces diverging average addition-collision deficit**:
if `v10 (a n) = o(n^ε)` and `(D r_n).length ≤ C * n`, then for every `K : ℕ`, eventually
`K * n < ∑_{i < n} (zeroCarries + noCarryOverlap + carryContinueOverlap + carryAbsorbs)(a i, a (i+1))`. -/
theorem greedy_subpoly_v10_and_linear_queue_forces_superlinear_deficit
    {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (hsub : ∀ d ≥ 1, ∀ C ≥ 1, ∃ N₀, ∀ n ≥ N₀, C * (v10 (a n) + 1) ^ d < n)
    {C : ℕ} (hqueue : ∀ n ≥ 11, ∀ r, Lag a (n + 1) r → (D r).length ≤ C * n) :
    ∀ K, ∃ N₀, ∀ n ≥ N₀,
      K * n < ∑ i ∈ Finset.range n,
        (zeroCarries (a i) (a (i + 1)) + noCarryOverlap (a i) (a (i + 1)) +
         carryContinueOverlap (a i) (a (i + 1)) + carryAbsorbs (a i) (a (i + 1))) := by
  intro K
  obtain ⟨N₁, hN₁⟩ := greedy_subpoly_v10_forces_superlinear_queue_or_deficit ha hsub (K + C)
  refine ⟨max N₁ 11, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left N₁ 11).trans hn
  have hn11 : 11 ≤ n := (le_max_right N₁ 11).trans hn
  obtain ⟨r, lag, _, _, _⟩ := (actual_queue ha).1.2 n hn11
  have hgt := hN₁ n hn1 r lag
  have hq := hqueue n hn11 r lag
  have hnz_le : nz r ≤ (D r).length := by have := zeros_add_nz_eq_len r; omega
  have hcongr : ∑ i ∈ Finset.range n, nzDeficit (a i) (a (i + 1)) =
      ∑ i ∈ Finset.range n,
        (zeroCarries (a i) (a (i + 1)) + noCarryOverlap (a i) (a (i + 1)) +
         carryContinueOverlap (a i) (a (i + 1)) + carryAbsorbs (a i) (a (i + 1))) :=
    Finset.sum_congr rfl (fun i _ => nzDeficit_eq_four_terms (a i) (a (i + 1)))
  rw [← hcongr]
  have hmul : (K + C) * n = K * n + C * n := by ring
  omega

/-- **Sub-polynomial `v10` + bounded average length drops forces diverging average collision deficit**. -/
theorem greedy_subpoly_v10_and_bounded_avg_drops_forces_superlinear_deficit
    {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (hsub : ∀ d ≥ 1, ∀ C ≥ 1, ∃ N₀, ∀ n ≥ N₀, C * (v10 (a n) + 1) ^ d < n)
    {C : ℕ} (hdrops : ∀ n ≥ 11, ∑ i ∈ Finset.range n, lenDrop (a i) (a (i + 1)) ≤ C * n) :
    ∀ K, ∃ N₀, ∀ n ≥ N₀, K * n < ∑ i ∈ Finset.range n, nzDeficit (a i) (a (i + 1)) := by
  intro K
  obtain ⟨N₁, hN₁⟩ := greedy_subpoly_v10_forces_superlinear_nz ha hsub (K + C + 1)
  refine ⟨max N₁ 11, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left N₁ 11).trans hn
  have hn11 : 11 ≤ n := (le_max_right N₁ 11).trans hn
  have hgt := hN₁ n hn1
  have hbd := greedy_drops_add_deficit_add_n_ge_sum_nz ha hn11
  have hd := hdrops n hn11
  have hmul : (K + C + 1) * n = K * n + C * n + n := by ring
  omega

/-- **Bounded `v10` + linear queue length forces explicit logarithmic collision-deficit growth**:
if `v10 (a n) ≤ B` and `(D r_n).length ≤ C * n`, then for all `k` and all
`n ≥ 12 + 2 * 10 ^ (k * (B + 1))`,
`k * n ≤ 2 * (1 + C * n + ∑_{i < n} nzDeficit (a i) (a (i+1)))`. -/
theorem greedy_bounded_v10_and_linear_queue_forces_log_deficit
    {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {B C : ℕ} (hB : ∀ n, v10 (a n) ≤ B)
    (hqueue : ∀ n ≥ 11, ∀ r, Lag a (n + 1) r → (D r).length ≤ C * n)
    {k n : ℕ} (hn : 12 + 2 * 10 ^ (k * (B + 1)) ≤ n) :
    k * n ≤ 2 * (1 + C * n + ∑ i ∈ Finset.range n, nzDeficit (a i) (a (i + 1))) := by
  have hn11 : 11 ≤ n := by omega
  obtain ⟨r, lag, _, _, _⟩ := (actual_queue ha).1.2 n hn11
  have hlog := greedy_bounded_v10_forces_log_sum_nz ha hB hn
  have heq := greedy_sum_nz_eq_queue_add_deficit_add_one ha hn11 lag
  have hq := hqueue n hn11 r lag
  have hnz_le : nz r ≤ (D r).length := by have := zeros_add_nz_eq_len r; omega
  omega

end Sum301.NzLengthTradeoff
