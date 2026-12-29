import SubsequenceNormality
/-!
# The Real Constant `α_A303462 = 0.D(0)D(1)D(2)...`: Irrationality, Weyl Equidistribution,
Effective Discrepancy, and Power-Base Normality

Studies the canonical base-10 real constant formed by concatenating the decimal digits of
OEIS A303462:
`a303462Real := ∑' n : ℕ, (D n : ℝ) / (10 : ℝ) ^ (n + 1)`.

Proves unconditionally (zero `sorry`, pure `[propext, Classical.choice, Quot.sound]`):
* `a303462Real_mem_Ico`: `0 ≤ a303462Real < 1` and exact shift identity
  `Int.fract ((10 : ℝ) ^ n * a303462Real) = tailReal n`.
* `tailReal_no_all_nines`: `D` is never eventually all `9`s (from `KLEffective`), so
  `0 ≤ tailReal n < 1` strictly for every `n : ℕ`, giving unique base-10 expansion:
  `⌊10 * tailReal n⌋₊ = D n` and `blockVal h n = ⌊10 ^ h * tailReal n⌋₊`.
* `a303462Real_irrational`: `Irrational a303462Real` (via pigeonhole on rational remainders
  vs non-eventual-periodicity of `D`).
* `a303462Real_discrepancy_bound`: for every `0 ≤ α ≤ β ≤ 1`, `h ≥ 1`, and `M ≥ 2`,
  `|#{n < M | Int.fract ((10 : ℝ)^n * a303462Real) ∈ [α, β)} / M - (β - α)| ≤
    2 / 10^h + 2 * √(12500 * h^2 / log₂ M)`.
* `a303462Real_weyl_equidistributed`: for every `0 ≤ α ≤ β ≤ 1`,
  `#{n < M | Int.fract ((10 : ℝ)^n * a303462Real) ∈ [α, β)} / M → β - α` as `M → ∞`.
* `a303462Real_power_base_normal`: for every `h ≥ 1` and every base-`10^h` digit `d < 10^h`,
  `#{q < Q | ⌊(10 : ℝ)^h * Int.fract (((10 : ℝ)^h)^q * a303462Real)⌋₊ = d} / Q → 1 / 10^h`.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

/-! ## 1. The shifted decimal tails `tailReal n` and exact digit extraction -/

theorem summable_tail (n : ℕ) : Summable (fun k : ℕ => (D (n + k) : ℝ) / (10 : ℝ) ^ (k + 1)) := by
  have hgeom : Summable (fun k : ℕ => (9 : ℝ) * ((1 / 10 : ℝ) ^ k / 10)) := by
    have h1 : Summable (fun k : ℕ => (1 / 10 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact (h1.div_const 10).mul_left 9
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hgeom
  have hd : (D (n + k) : ℝ) ≤ 9 := by exact_mod_cast (show D (n + k) ≤ 9 by have := bounded (n + k); omega)
  have hpow : (1 / 10 : ℝ) ^ k / 10 = 1 / (10 : ℝ) ^ (k + 1) := by
    rw [one_div_pow, div_div, ← pow_succ]
  rw [hpow]
  calc (D (n + k) : ℝ) / (10 : ℝ) ^ (k + 1)
      = (D (n + k) : ℝ) * (1 / (10 : ℝ) ^ (k + 1)) := by ring
    _ ≤ 9 * (1 / (10 : ℝ) ^ (k + 1)) := mul_le_mul_of_nonneg_right hd (by positivity)

/-- Shifted decimal tail `∑' k, D (n + k) / 10^(k + 1)`. -/
def tailReal (n : ℕ) : ℝ := ∑' k : ℕ, (D (n + k) : ℝ) / (10 : ℝ) ^ (k + 1)

/-- The canonical real constant of OEIS A303462: `0.D(0)D(1)D(2)...`. -/
def a303462Real : ℝ := tailReal 0

theorem tailReal_nonneg (n : ℕ) : 0 ≤ tailReal n :=
  tsum_nonneg fun _ => by positivity

/-- Exact recurrence `10 * tailReal n = D n + tailReal (n + 1)`. -/
theorem ten_mul_tailReal (n : ℕ) : 10 * tailReal n = (D n : ℝ) + tailReal (n + 1) := by
  unfold tailReal
  rw [(summable_tail n).tsum_eq_zero_add]
  simp only [Nat.add_zero, zero_add, pow_one, mul_add]
  have h0 : 10 * ((D n : ℝ) / 10) = (D n : ℝ) := by ring
  rw [h0]
  congr 1
  rw [← tsum_mul_left]
  apply tsum_congr; intro k
  rw [show n + (k + 1) = (n + 1) + k by omega, pow_succ (10 : ℝ) (k + 1)]
  field_simp

/-- General `10^h` shift formula: `10^h * tailReal n = blockNat h n + tailReal (n + h)`. -/
def blockNat (h n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range h, D (n + j) * 10 ^ (h - 1 - j)

theorem blockNat_lt (h n : ℕ) : blockNat h n < 10 ^ h := by
  induction h generalizing n with
  | zero => simp [blockNat]
  | succ h ih =>
    have hsplit : blockNat (h + 1) n = D n * 10 ^ h + blockNat h (n + 1) := by
      unfold blockNat
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero, Nat.add_sub_cancel, Nat.sub_zero]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl; intro j hj
      have hjh : j < h := Finset.mem_range.mp hj
      have h1 : n + (j + 1) = (n + 1) + j := by omega
      have h2 : h - (j + 1) = h - 1 - j := by omega
      rw [h1, h2]
    rw [hsplit, pow_succ']
    have hd : D n ≤ 9 := by have := bounded n; omega
    have hsub := ih (n + 1)
    nlinarith

theorem pow_ten_mul_tailReal (h n : ℕ) :
    (10 : ℝ) ^ h * tailReal n = (blockNat h n : ℝ) + tailReal (n + h) := by
  induction h generalizing n with
  | zero => simp [blockNat]
  | succ h ih =>
    have hsplit : blockNat (h + 1) n = D n * 10 ^ h + blockNat h (n + 1) := by
      unfold blockNat
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero, Nat.add_sub_cancel, Nat.sub_zero]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl; intro j hj
      have hjh : j < h := Finset.mem_range.mp hj
      rw [show n + (j + 1) = (n + 1) + j by omega, show h - (j + 1) = h - 1 - j by omega]
    calc (10 : ℝ) ^ (h + 1) * tailReal n
        = (10 : ℝ) ^ h * (10 * tailReal n) := by rw [pow_succ]; ring
      _ = (10 : ℝ) ^ h * ((D n : ℝ) + tailReal (n + 1)) := by rw [ten_mul_tailReal]
      _ = (D n : ℝ) * (10 : ℝ) ^ h + (10 : ℝ) ^ h * tailReal (n + 1) := by ring
      _ = (D n : ℝ) * (10 : ℝ) ^ h + ((blockNat h (n + 1) : ℝ) + tailReal (n + 1 + h)) := by rw [ih]
      _ = (blockNat (h + 1) n : ℝ) + tailReal (n + (h + 1)) := by
          rw [hsplit, show n + 1 + h = n + (h + 1) by omega]; push_cast; ring

/-- Every block occurs arbitrarily late in `D` (from `KLEffective.block_first_occurrence_kl`
applied to a padded block of length `N + h`). -/
theorem exists_block_after {h : ℕ} (hh : 1 ≤ h) (u : Fin h → Fin 10) (N : ℕ) :
    ∃ y ≥ N, ∀ j : Fin h, D (y + j.val) = (u j).val := by
  let L := N + h
  have hL : 1 ≤ L := by omega
  let v : Fin L → Fin 10 := fun t =>
    if ht : N ≤ t.val then u ⟨t.val - N, by have := t.isLt; omega⟩ else 0
  obtain ⟨y, _, hy⟩ := block_first_occurrence_kl hL (M := 2 ^ (25000 * L ^ 2 * 10 ^ L + 1)) le_rfl v
  refine ⟨y + N, by omega, fun j => ?_⟩
  have h1 := hy ⟨N + j.val, by have := j.isLt; dsimp [L]; omega⟩
  dsimp only [v] at h1
  rw [dif_pos (by omega)] at h1
  have hsub : N + j.val - N = j.val := by omega
  have hfin : (⟨N + j.val - N, by have := j.isLt; omega⟩ : Fin h) = j := Fin.ext hsub
  rw [hfin] at h1
  rwa [Nat.add_assoc]

/-- `D` is never eventually all `9`s: for every `n`, some `k` has `D (n + k) ≠ 9`. -/
theorem exists_ne_nine_after (n : ℕ) : ∃ k : ℕ, D (n + k) ≠ 9 := by
  obtain ⟨y, hyn, hy⟩ := exists_block_after (h := 1) le_rfl (fun _ => 0) n
  refine ⟨y - n, ?_⟩
  have h0 := hy ⟨0, by decide⟩
  simp only [Nat.add_zero] at h0
  rw [show n + (y - n) = y by omega, h0]
  decide

/-- Strict upper bound `tailReal n < 1` for every `n : ℕ` (no eventually-all-9 tail!). -/
theorem tailReal_lt_one (n : ℕ) : tailReal n < 1 := by
  obtain ⟨k₀, hk₀⟩ := exists_ne_nine_after n
  have hsum9 : (∑' k : ℕ, (9 : ℝ) / (10 : ℝ) ^ (k + 1)) = 1 := by
    have h1 : (fun k : ℕ => (9 : ℝ) / (10 : ℝ) ^ (k + 1)) =
        fun k : ℕ => (9 / 10 : ℝ) * (1 / 10 : ℝ) ^ k := by
      funext k; rw [one_div_pow, pow_succ']; ring
    rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hsumm9 : Summable (fun k : ℕ => (9 : ℝ) / (10 : ℝ) ^ (k + 1)) := by
    have h1 : (fun k : ℕ => (9 : ℝ) / (10 : ℝ) ^ (k + 1)) =
        fun k : ℕ => (9 / 10 : ℝ) * (1 / 10 : ℝ) ^ k := by
      funext k; rw [one_div_pow, pow_succ']; ring
    rw [h1]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  rw [← hsum9]
  unfold tailReal
  have hle : ∀ k, (D (n + k) : ℝ) / (10 : ℝ) ^ (k + 1) ≤ (9 : ℝ) / (10 : ℝ) ^ (k + 1) := fun k => by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (show D (n + k) ≤ 9 by have := bounded (n + k); omega)
  have hlt : (D (n + k₀) : ℝ) / (10 : ℝ) ^ (k₀ + 1) < (9 : ℝ) / (10 : ℝ) ^ (k₀ + 1) := by
    apply div_lt_div_of_pos_right _ (by positivity)
    exact_mod_cast (show D (n + k₀) < 9 by have := bounded (n + k₀); omega)
  exact Summable.tsum_lt_tsum (i := k₀) hle hlt (summable_tail n) hsumm9

/-- Exact fractional part: `Int.fract (10^n * a303462Real) = tailReal n`. -/
theorem fract_pow_ten_a303462Real (n : ℕ) :
    Int.fract ((10 : ℝ) ^ n * a303462Real) = tailReal n := by
  have h := pow_ten_mul_tailReal n 0
  rw [Nat.zero_add] at h
  change (10 : ℝ) ^ n * a303462Real = (blockNat n 0 : ℝ) + tailReal n at h
  rw [h, show (blockNat n 0 : ℝ) = ((blockNat n 0 : ℤ) : ℝ) by norm_cast,
    add_comm, Int.fract_add_intCast,
    Int.fract_eq_self.mpr ⟨tailReal_nonneg n, tailReal_lt_one n⟩]

/-- Exact base-`10^h` digit extraction: `⌊10^h * tailReal n⌋₊ = blockNat h n`. -/
theorem floor_pow_ten_tailReal (h n : ℕ) :
    ⌊(10 : ℝ) ^ h * tailReal n⌋₊ = blockNat h n := by
  rw [pow_ten_mul_tailReal h n]
  exact Nat.floor_eq_iff (by linarith [tailReal_nonneg (n + h)]) |>.mpr
    ⟨by linarith [tailReal_nonneg (n + h)], by linarith [tailReal_lt_one (n + h)]⟩

/-- Exact decimal digit extraction: `⌊10 * tailReal n⌋₊ = D n`. -/
theorem floor_ten_tailReal (n : ℕ) : ⌊10 * tailReal n⌋₊ = D n := by
  have h := floor_pow_ten_tailReal 1 n
  simp only [pow_one, blockNat, Finset.range_one, Finset.sum_singleton, Nat.add_zero,
    Nat.sub_self, pow_zero, mul_one] at h
  exact h

/-! ## 2. Unconditional Irrationality of `a303462Real` -/

/-- `D` is not eventually periodic of any positive period `P ≥ 1`. -/
theorem D_not_eventually_periodic {P : ℕ} (hP : 1 ≤ P) (N₀ : ℕ) :
    ∃ n ≥ N₀, D (n + P) ≠ D n := by
  let u : Fin (P + 1) → Fin 10 := fun j => if j.val = P then 1 else 0
  obtain ⟨y, hyN, hy⟩ := exists_block_after (h := P + 1) (by omega) u N₀
  refine ⟨y, hyN, ?_⟩
  have h0 := hy ⟨0, by omega⟩
  have hP' := hy ⟨P, by omega⟩
  dsimp only [u] at h0 hP'
  rw [if_neg (by omega)] at h0
  rw [if_pos rfl] at hP'
  simp only [Nat.add_zero] at h0
  rw [h0, hP']; decide

/-- Unconditional irrationality of the OEIS A303462 decimal constant `0.D(0)D(1)D(2)...`. -/
theorem a303462Real_irrational : Irrational a303462Real := by
  intro ⟨q, hq⟩
  -- Write `q = a / b` with `b = q.den ≥ 1`.
  let b : ℕ := q.den
  have hb : 1 ≤ b := q.pos
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  -- For every `n`, `b * tailReal n` is an integer in `{0, 1, ..., b - 1}`.
  have hint : ∀ n : ℕ, ∃ r < b, (r : ℝ) = (b : ℝ) * tailReal n := by
    intro n
    have hmul : (b : ℝ) * ((10 : ℝ) ^ n * a303462Real) = ((10 ^ n : ℤ) * q.num : ℤ) := by
      rw [← hq, Rat.cast_def]
      dsimp only [b]
      push_cast
      field_simp [hb_pos.ne']
    have htail := pow_ten_mul_tailReal n 0
    rw [Nat.zero_add] at htail
    change (10 : ℝ) ^ n * a303462Real = (blockNat n 0 : ℝ) + tailReal n at htail
    have hz : (b : ℝ) * tailReal n =
        (((10 ^ n : ℤ) * q.num - (b : ℤ) * (blockNat n 0 : ℤ) : ℤ) : ℝ) := by
      push_cast at hmul ⊢; linarith [hmul, congrArg (fun x => (b : ℝ) * x) htail]
    let z : ℤ := (10 ^ n : ℤ) * q.num - (b : ℤ) * (blockNat n 0 : ℤ)
    have hz_nn : 0 ≤ z := by
      have h0 : (0 : ℝ) ≤ (z : ℝ) := by rw [← hz]; exact mul_nonneg hb_pos.le (tailReal_nonneg n)
      exact_mod_cast h0
    have hz_lt : z < (b : ℤ) := by
      have h1 : (z : ℝ) < (b : ℝ) := by
        rw [← hz]; exact (mul_lt_mul_of_pos_left (tailReal_lt_one n) hb_pos).trans_eq (mul_one _)
      exact_mod_cast h1
    refine ⟨z.toNat, by omega, ?_⟩
    have hcast : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by
      have : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz_nn
      exact_mod_cast this
    rw [hcast, ← hz]
  let rem (n : ℕ) : Fin b := ⟨Classical.choose (hint n), (Classical.choose_spec (hint n)).1⟩
  have hrem_eq (n : ℕ) : ((rem n).val : ℝ) = (b : ℝ) * tailReal n :=
    (Classical.choose_spec (hint n)).2
  -- Pigeonhole on `Fin (b + 1) → Fin b` yields `n₁ < n₂` with `tailReal n₁ = tailReal n₂`.
  have hnot_inj : ¬Function.Injective (fun i : Fin (b + 1) => rem i.val) := by
    intro hinj
    have hle := Fintype.card_le_of_injective _ hinj
    simp at hle
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨i₁, i₂, heq_rem, hne⟩ := hnot_inj
  have htail_eq_pair : tailReal i₁.val = tailReal i₂.val := by
    have h1 : ((rem i₁.val).val : ℝ) = ((rem i₂.val).val : ℝ) := by rw [heq_rem]
    rw [hrem_eq, hrem_eq] at h1
    exact mul_left_cancel₀ hb_pos.ne' h1
  -- WLOG `n₁ < n₂`, so `tailReal (n₁ + k) = tailReal (n₂ + k)` for all `k`, hence `D` is periodic!
  have hper_of_eq : ∀ n₁ n₂ : ℕ, n₁ < n₂ → tailReal n₁ = tailReal n₂ → False := by
    intro n₁ n₂ hlt hEq
    have hall : ∀ k : ℕ, tailReal (n₁ + k) = tailReal (n₂ + k) := by
      intro k; induction k with
      | zero => simpa using hEq
      | succ k ih =>
        have hd : D (n₁ + k) = D (n₂ + k) := by
          rw [← floor_ten_tailReal, ← floor_ten_tailReal, ih]
        have h1 := ten_mul_tailReal (n₁ + k)
        have h2 := ten_mul_tailReal (n₂ + k)
        rw [show n₁ + k + 1 = n₁ + (k + 1) by omega] at h1
        rw [show n₂ + k + 1 = n₂ + (k + 1) by omega] at h2
        rw [ih, hd] at h1
        linarith
    obtain ⟨m, hmn₁, hdiff⟩ := D_not_eventually_periodic (P := n₂ - n₁) (by omega) n₁
    have h1 := hall (m - n₁)
    have h2 : D (n₁ + (m - n₁)) = D (n₂ + (m - n₁)) := by
      rw [← floor_ten_tailReal, ← floor_ten_tailReal, h1]
    rw [show n₁ + (m - n₁) = m by omega, show n₂ + (m - n₁) = m + (n₂ - n₁) by omega] at h2
    exact hdiff h2.symm
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hper_of_eq i₁.val i₂.val hlt htail_eq_pair
  · exact hper_of_eq i₂.val i₁.val hgt htail_eq_pair.symm

/-! ## 3. Effective Weyl Discrepancy & Equidistribution of `{10^n · a303462Real}` -/

/-- Decoding a natural number `c < 10^h` into its length-`h` big-endian decimal word. -/
def natToWord (h c : ℕ) : Fin h → Fin 10 :=
  fun j => ⟨(c / 10 ^ (h - 1 - j.val)) % 10, Nat.mod_lt _ (by decide)⟩

/-- Big-endian decimal value of a length-`h` word `u : Fin h → Fin 10`. -/
def wordToNat {h : ℕ} (u : Fin h → Fin 10) : ℕ :=
  ∑ j ∈ Finset.range h, (if hj : j < h then (u ⟨j, hj⟩).val else 0) * 10 ^ (h - 1 - j)

private theorem wordToNat_succ {h : ℕ} (u : Fin (h + 1) → Fin 10) :
    wordToNat u = (u ⟨0, by omega⟩).val * 10 ^ h +
      wordToNat (fun j : Fin h => u ⟨j.val + 1, by omega⟩) := by
  unfold wordToNat
  rw [Finset.sum_range_succ']
  simp only [Nat.add_sub_cancel, Nat.sub_zero, Nat.zero_lt_succ, ↓reduceDIte]
  rw [add_comm]; congr 1
  apply Finset.sum_congr rfl; intro j hj
  have hjh : j < h := Finset.mem_range.mp hj
  simp only [hjh, show j + 1 < h + 1 by omega, ↓reduceDIte]
  congr 2; omega

theorem wordToNat_lt : ∀ {h : ℕ} (u : Fin h → Fin 10), wordToNat u < 10 ^ h
  | 0, _ => by simp [wordToNat]
  | h + 1, u => by
    rw [wordToNat_succ, pow_succ']
    have h0 : (u ⟨0, by omega⟩).val ≤ 9 := by have := (u ⟨0, by omega⟩).isLt; omega
    have hsub := wordToNat_lt (fun j : Fin h => u ⟨j.val + 1, by omega⟩)
    nlinarith

theorem wordToNat_injective : ∀ {h : ℕ}, Function.Injective (@wordToNat h)
  | 0, u₁, u₂, _ => funext fun j => Fin.elim0 j
  | h + 1, u₁, u₂, heq => by
    let u₁' : Fin h → Fin 10 := fun j => u₁ ⟨j.val + 1, by omega⟩
    let u₂' : Fin h → Fin 10 := fun j => u₂ ⟨j.val + 1, by omega⟩
    rw [wordToNat_succ u₁, wordToNat_succ u₂] at heq
    have hl1 : wordToNat u₁' < 10 ^ h := wordToNat_lt u₁'
    have hl2 : wordToNat u₂' < 10 ^ h := wordToNat_lt u₂'
    have h0_eq : (u₁ ⟨0, by omega⟩).val = (u₂ ⟨0, by omega⟩).val := by
      have hp : 0 < 10 ^ h := by positivity
      have h1 := congrArg (· / 10 ^ h) heq
      rw [add_comm _ (wordToNat u₁'), Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hl1, zero_add,
        add_comm _ (wordToNat u₂'), Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hl2, zero_add] at h1
      exact h1
    have htail_eq : wordToNat u₁' = wordToNat u₂' := by
      change (u₁ ⟨0, by omega⟩).val * 10 ^ h + wordToNat u₁' =
          (u₂ ⟨0, by omega⟩).val * 10 ^ h + wordToNat u₂' at heq
      rw [h0_eq] at heq; omega
    have hsub : u₁' = u₂' := wordToNat_injective htail_eq
    funext j
    cases hj : j.val with
    | zero =>
      have : j = ⟨0, by omega⟩ := Fin.ext hj
      rw [this]; exact Fin.ext h0_eq
    | succ k =>
      have hk : k < h := by have := j.isLt; omega
      have : j = ⟨k + 1, by omega⟩ := Fin.ext hj
      rw [this]
      exact congrFun hsub ⟨k, hk⟩

theorem wordToNat_natToWord : ∀ {h c : ℕ}, c < 10 ^ h → wordToNat (natToWord h c) = c
  | 0, c, hc => by simp at hc; simp [wordToNat, hc]
  | h + 1, c, hc => by
    rw [wordToNat_succ]
    have htop : (natToWord (h + 1) c ⟨0, by omega⟩).val = c / 10 ^ h := by
      unfold natToWord; simp only [Nat.add_sub_cancel, Nat.sub_zero]
      apply Nat.mod_eq_of_lt
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_succ']
      exact hc
    have htail_fn : (fun j : Fin h => natToWord (h + 1) c ⟨j.val + 1, by omega⟩) =
        natToWord h (c % 10 ^ h) := by
      funext j; apply Fin.ext
      unfold natToWord; dsimp only
      have hexp : h + 1 - 1 - (j.val + 1) = h - 1 - j.val := by omega
      rw [hexp]
      have hpow_h : 10 ^ h = 10 ^ (h - 1 - j.val) * (10 * 10 ^ j.val) := by
        rw [← pow_succ', ← pow_add, show h - 1 - j.val + (j.val + 1) = h by omega]
      have hdecomp : c = c % 10 ^ h + 10 ^ (h - 1 - j.val) * (10 * (10 ^ j.val * (c / 10 ^ h))) := by
        calc c = c % 10 ^ h + 10 ^ h * (c / 10 ^ h) := (Nat.mod_add_div c (10 ^ h)).symm
          _ = c % 10 ^ h + 10 ^ (h - 1 - j.val) * (10 * (10 ^ j.val * (c / 10 ^ h))) := by
              rw [hpow_h]; ring
      conv_lhs => rw [hdecomp]
      rw [Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
    rw [htop, htail_fn, wordToNat_natToWord (Nat.mod_lt _ (by positivity)),
      mul_comm (c / 10 ^ h), Nat.div_add_mod]

/-- `blockNat h n = c` iff the `h`-digit block `D[n .. n + h)` equals `natToWord h c`. -/
theorem blockNat_eq_iff {h n c : ℕ} (hc : c < 10 ^ h) :
    blockNat h n = c ↔ ∀ j : Fin h, D (n + j.val) = (natToWord h c j).val := by
  constructor
  · intro heq j
    rw [← heq]
    unfold natToWord
    dsimp only
    have hsplit : blockNat h n =
        (∑ i ∈ Finset.range (j.val + 1), D (n + i) * 10 ^ (j.val - i)) * 10 ^ (h - 1 - j.val) +
        ∑ i ∈ Finset.Ico (j.val + 1) h, D (n + i) * 10 ^ (h - 1 - i) := by
      unfold blockNat
      have h1 := Finset.sum_Ico_consecutive (f := fun i => D (n + i) * 10 ^ (h - 1 - i))
        (Nat.zero_le (j.val + 1)) (show j.val + 1 ≤ h by omega)
      rw [Nat.Ico_zero_eq_range, Nat.Ico_zero_eq_range] at h1
      rw [← h1]
      congr 1
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i hi
      have hij : i ≤ j.val := by have := Finset.mem_range.mp hi; omega
      rw [mul_assoc, ← pow_add, show j.val - i + (h - 1 - j.val) = h - 1 - i by omega]
    have htail_lt : ∑ i ∈ Finset.Ico (j.val + 1) h, D (n + i) * 10 ^ (h - 1 - i) < 10 ^ (h - 1 - j.val) := by
      have hshift : ∑ i ∈ Finset.Ico (j.val + 1) h, D (n + i) * 10 ^ (h - 1 - i) =
          blockNat (h - 1 - j.val) (n + j.val + 1) := by
        unfold blockNat
        rw [← Nat.Ico_zero_eq_range]
        have hIco := Finset.sum_Ico_add' (f := fun i => D (n + i) * 10 ^ (h - 1 - i))
          0 (h - 1 - j.val) (j.val + 1)
        rw [zero_add, show h - 1 - j.val + (j.val + 1) = h by omega] at hIco
        rw [← hIco]
        apply Finset.sum_congr rfl; intro i hi
        have hi_lt : i < h - 1 - j.val := (Finset.mem_Ico.mp hi).2
        rw [show n + (i + (j.val + 1)) = n + j.val + 1 + i by omega,
          show h - 1 - (i + (j.val + 1)) = h - 1 - j.val - 1 - i by omega]
      rw [hshift]; exact blockNat_lt _ _
    rw [hsplit, mul_comm _ (10 ^ (h - 1 - j.val)),
      Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 10)), Nat.div_eq_of_lt htail_lt,
      add_zero, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    have hdvd : 10 ∣ ∑ i ∈ Finset.range j.val, D (n + i) * 10 ^ (j.val - i) := by
      apply Finset.dvd_sum; intro i hi
      have hij : i < j.val := Finset.mem_range.mp hi
      refine dvd_mul_of_dvd_right ?_ _
      exact dvd_pow_self 10 (by omega)
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (bounded _)]
  · intro hall
    rw [← wordToNat_natToWord hc]
    unfold blockNat wordToNat
    apply Finset.sum_congr rfl; intro j hj
    have hjh : j < h := Finset.mem_range.mp hj
    rw [dif_pos hjh, hall ⟨j, hjh⟩]

/-- Effective Weyl discrepancy bound for `n ↦ Int.fract (10^n * a303462Real)` on any
subinterval `[α, β) ⊆ [0, 1)`:
`|#{n < M | Int.fract (10^n * a303462Real) ∈ [α, β)} / M - (β - α)| ≤
  2 / 10^h + 2 * √(12500 * h^2 / log₂ M)`. -/
theorem a303462Real_discrepancy_bound {M h : ℕ} (hM : 2 ≤ M) (hh : 1 ≤ h)
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    let cnt := ((Finset.range M).filter fun n =>
      α ≤ Int.fract ((10 : ℝ) ^ n * a303462Real) ∧
      Int.fract ((10 : ℝ) ^ n * a303462Real) < β).card
    |(cnt : ℝ) / (M : ℝ) - (β - α)| ≤
      2 / (10 : ℝ) ^ h + 2 * Real.sqrt (12500 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by
  intro cnt
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have h10pos : (0 : ℝ) < (10 : ℝ) ^ h := by positivity
  -- Grid indices `a_in, b_in` (inner) and `a_out, b_out` (outer) on `10^(-h)` grid.
  let E_out : Finset (Fin h → Fin 10) := Finset.univ.filter fun u =>
    α < ((wordToNat u + 1 : ℕ) : ℝ) / (10 : ℝ) ^ h ∧ ((wordToNat u : ℕ) : ℝ) / (10 : ℝ) ^ h < β
  let E_in : Finset (Fin h → Fin 10) := Finset.univ.filter fun u =>
    α ≤ ((wordToNat u : ℕ) : ℝ) / (10 : ℝ) ^ h ∧ ((wordToNat u + 1 : ℕ) : ℝ) / (10 : ℝ) ^ h ≤ β
  -- Helper: for any event `E ⊆ (Fin h → Fin 10)`, `|∑_{u ∈ E} empLaw M h u - |E| / 10^h| ≤ 2 * tv`.
  have hevent_err (E : Finset (Fin h → Fin 10)) :
      |(∑ u ∈ E, empLaw M h u) - (E.card : ℝ) / (10 : ℝ) ^ h| ≤
        2 * Real.sqrt (12500 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by
    have hunifE : (E.card : ℝ) / (10 : ℝ) ^ h = ∑ u ∈ E, (unifLaw u : ℝ) := by
      have hu : ∀ u : Fin h → Fin 10, (unifLaw u : ℝ) = 1 / (10 : ℝ) ^ h := fun u => by
        unfold unifLaw; simp [Fintype.card_fin]
      rw [Finset.sum_congr rfl (fun u _ => hu u), Finset.sum_const, nsmul_eq_mul]; ring
    rw [hunifE, ← Finset.sum_sub_distrib]
    have h1 : |∑ u ∈ E, (empLaw M h u - unifLaw u)| ≤ 2 * tvDist (empLaw M h) unifLaw := by
      unfold tvDist
      calc |∑ u ∈ E, (empLaw M h u - unifLaw u)|
          ≤ ∑ u ∈ E, |empLaw M h u - unifLaw u| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ u : Fin h → Fin 10, |empLaw M h u - unifLaw u| :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
        _ = 2 * ((1 / 2 : ℝ) * ∑ u : Fin h → Fin 10, |empLaw M h u - unifLaw u|) := by ring
    have hpinsk := pinsker_ineq (empLaw M h) unifLaw (empLaw_nonneg M h)
      (fun _ => by unfold unifLaw; positivity) (sum_empLaw (by omega) h) (by unfold unifLaw; simp)
    have hkl := kl_bound hM hh
    unfold kl at hkl
    have hdiv : klDiv (empLaw M h) unifLaw / 2 ≤ 12500 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ) := by
      have : (25000 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) / 2 =
          12500 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ) := by ring
      linarith
    exact h1.trans (by linarith [Real.sqrt_le_sqrt hdiv])
  -- Relate `∑_{u ∈ E} empLaw M h u` to `#{n < M | word(n) ∈ E} / M`.
  have hsum_emp (E : Finset (Fin h → Fin 10)) :
      ∑ u ∈ E, empLaw M h u =
        (((Finset.range M).filter fun n =>
          (fun j : Fin h => (⟨D (n + j.val), bounded _⟩ : Fin 10)) ∈ E).card : ℝ) / (M : ℝ) := by
    unfold empLaw
    rw [← Finset.sum_div]
    congr 1
    have hnat : ∑ u ∈ E, ((Finset.range M).filter fun y => ∀ j : Fin h, D (y + j.val) = (u j).val).card =
        ((Finset.range M).filter fun n =>
          (fun j : Fin h => (⟨D (n + j.val), bounded _⟩ : Fin 10)) ∈ E).card := by
      let S := (Finset.range M).filter fun n =>
        (fun j : Fin h => (⟨D (n + j.val), bounded _⟩ : Fin 10)) ∈ E
      have hfib := Finset.card_eq_sum_card_fiberwise (s := S) (t := E)
        (f := fun n (j : Fin h) => (⟨D (n + j.val), bounded _⟩ : Fin 10))
        (fun n hn => (Finset.mem_filter.mp hn).2)
      rw [hfib]
      apply Finset.sum_congr rfl; intro u hu
      congr 1; ext y; simp only [S, Finset.mem_filter, Finset.mem_range]
      constructor
      · intro ⟨hyM, hall⟩
        have hfun : (fun j : Fin h => (⟨D (y + j.val), bounded _⟩ : Fin 10)) = u := by
          funext j; exact Fin.ext (hall j)
        exact ⟨⟨hyM, hfun ▸ hu⟩, hfun⟩
      · intro ⟨⟨hyM, _⟩, hfun⟩
        exact ⟨hyM, fun j => congrArg Fin.val (congrFun hfun j)⟩
    exact_mod_cast hnat
  -- Every `n < M` has `tailReal n ∈ [blockNat h n / 10^h, (blockNat h n + 1) / 10^h)`.
  have hsand (n : ℕ) :
      ((blockNat h n : ℕ) : ℝ) / (10 : ℝ) ^ h ≤ Int.fract ((10 : ℝ) ^ n * a303462Real) ∧
      Int.fract ((10 : ℝ) ^ n * a303462Real) < ((blockNat h n + 1 : ℕ) : ℝ) / (10 : ℝ) ^ h := by
    rw [fract_pow_ten_a303462Real]
    have h1 := pow_ten_mul_tailReal h n
    have hnn := tailReal_nonneg (n + h)
    have hlt := tailReal_lt_one (n + h)
    constructor
    · rw [div_le_iff₀ h10pos]; linarith
    · rw [lt_div_iff₀ h10pos]; push_cast; linarith
  have hblock_val (n : ℕ) :
      wordToNat (fun j : Fin h => (⟨D (n + j.val), bounded _⟩ : Fin 10)) = blockNat h n := by
    unfold wordToNat blockNat
    apply Finset.sum_congr rfl; intro j hj
    rw [dif_pos (Finset.mem_range.mp hj)]
  -- Set inclusions: `E_in ⊆ cnt ⊆ E_out`.
  have hsub_in :
      (Finset.range M).filter (fun n => (fun j : Fin h => (⟨D (n + j.val), bounded _⟩ : Fin 10)) ∈ E_in) ⊆
      (Finset.range M).filter (fun n => α ≤ Int.fract ((10 : ℝ) ^ n * a303462Real) ∧
        Int.fract ((10 : ℝ) ^ n * a303462Real) < β) := by
    intro n hn
    have h1 := Finset.mem_filter.mp hn
    have h2 := (Finset.mem_filter.mp h1.2).2
    rw [hblock_val n] at h2
    have hs := hsand n
    exact Finset.mem_filter.mpr ⟨h1.1, h2.1.trans hs.1, hs.2.trans_le h2.2⟩
  have hsub_out :
      (Finset.range M).filter (fun n => α ≤ Int.fract ((10 : ℝ) ^ n * a303462Real) ∧
        Int.fract ((10 : ℝ) ^ n * a303462Real) < β) ⊆
      (Finset.range M).filter (fun n => (fun j : Fin h => (⟨D (n + j.val), bounded _⟩ : Fin 10)) ∈ E_out) := by
    intro n hn
    have h1 := Finset.mem_filter.mp hn
    have hs := hsand n
    refine Finset.mem_filter.mpr ⟨h1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [hblock_val n]
    exact ⟨lt_of_le_of_lt h1.2.1 hs.2, lt_of_le_of_lt hs.1 h1.2.2⟩
  -- Compare `|E_in| / 10^h` and `|E_out| / 10^h` with `β - α` via bijection `c ↦ natToWord h c`.
  have hbij_card (P : ℕ → Prop)
      {inst1 : DecidablePred fun u : Fin h → Fin 10 => P (wordToNat u)}
      {inst2 : DecidablePred P} :
      (@Finset.filter _ (fun u => P (wordToNat u)) inst1 Finset.univ).card =
      (@Finset.filter _ P inst2 (Finset.range (10 ^ h))).card := by
    apply Finset.card_bij (fun u _ => wordToNat u)
    · intro u hu
      exact (@Finset.mem_filter _ P inst2 _ _).mpr
        ⟨Finset.mem_range.mpr (wordToNat_lt u), ((@Finset.mem_filter _ _ inst1 _ _).mp hu).2⟩
    · intro u₁ _ u₂ _ heq; exact wordToNat_injective heq
    · intro c hc
      have hcm := (@Finset.mem_filter _ P inst2 _ _).mp hc
      exact ⟨natToWord h c,
        (@Finset.mem_filter _ _ inst1 _ _).mpr
          ⟨Finset.mem_univ _, by rw [wordToNat_natToWord (Finset.mem_range.mp hcm.1)]; exact hcm.2⟩,
        wordToNat_natToWord (Finset.mem_range.mp hcm.1)⟩
  -- Count integer grid intervals inside `[α, β)` and intersecting `[α, β)`.
  have hEin_ge : β - α - 2 / (10 : ℝ) ^ h ≤ (E_in.card : ℝ) / (10 : ℝ) ^ h := by
    let P_in : ℕ → Prop := fun c => α ≤ (c : ℝ) / (10 : ℝ) ^ h ∧ ((c + 1 : ℕ) : ℝ) / (10 : ℝ) ^ h ≤ β
    have hE_eq : E_in.card = ((Finset.range (10 ^ h)).filter P_in).card := hbij_card P_in
    rw [hE_eq]
    let lo := Nat.ceil (α * (10 : ℝ) ^ h)
    let hi := Nat.floor (β * (10 : ℝ) ^ h)
    have hsub : Finset.Ico lo hi ⊆ (Finset.range (10 ^ h)).filter P_in := by
      intro c hc
      have hcm := Finset.mem_Ico.mp hc
      have hc_lt : c < 10 ^ h := by
        have hhi_le : hi ≤ 10 ^ h := by
          dsimp [hi]
          exact Nat.floor_le_of_le (by push_cast; nlinarith)
        omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc_lt, ?_, ?_⟩
      · rw [le_div_iff₀ h10pos]
        have hlo_c : (lo : ℝ) ≤ (c : ℝ) := by exact_mod_cast hcm.1
        exact (Nat.le_ceil _).trans hlo_c
      · rw [div_le_iff₀ h10pos]
        have h1 : ((c + 1 : ℕ) : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hcm.2
        exact h1.trans (Nat.floor_le (mul_nonneg (hα.trans hαβ) h10pos.le))
    have hcard : hi - lo ≤ ((Finset.range (10 ^ h)).filter P_in).card := by
      simpa [Nat.card_Ico] using Finset.card_le_card hsub
    have hlo_ub : (lo : ℝ) < α * (10 : ℝ) ^ h + 1 := Nat.ceil_lt_add_one (by positivity)
    have hhi_lb : β * (10 : ℝ) ^ h - 1 < (hi : ℝ) := by
      have := Nat.lt_floor_add_one (β * (10 : ℝ) ^ h); linarith
    have hdiff : (hi : ℝ) - (lo : ℝ) ≤ (((Finset.range (10 ^ h)).filter P_in).card : ℝ) := by
      by_cases hle : lo ≤ hi
      · have : ((hi - lo : ℕ) : ℝ) = (hi : ℝ) - (lo : ℝ) := Nat.cast_sub hle
        rw [← this]; exact_mod_cast hcard
      · have hneg : (hi : ℝ) - (lo : ℝ) ≤ 0 := by
          have : (hi : ℝ) ≤ (lo : ℝ) := by exact_mod_cast (show hi ≤ lo by omega)
          linarith
        exact hneg.trans (by positivity)
    have hnum : (β - α) * (10 : ℝ) ^ h - 2 ≤ (((Finset.range (10 ^ h)).filter P_in).card : ℝ) := by linarith
    rw [show β - α - 2 / (10 : ℝ) ^ h = ((β - α) * (10 : ℝ) ^ h - 2) / (10 : ℝ) ^ h by
      field_simp [h10pos.ne']]
    exact div_le_div_of_nonneg_right hnum h10pos.le
  have hEout_le : (E_out.card : ℝ) / (10 : ℝ) ^ h ≤ β - α + 2 / (10 : ℝ) ^ h := by
    let P_out : ℕ → Prop := fun c => α < ((c + 1 : ℕ) : ℝ) / (10 : ℝ) ^ h ∧ (c : ℝ) / (10 : ℝ) ^ h < β
    have hE_eq : E_out.card = ((Finset.range (10 ^ h)).filter P_out).card := hbij_card P_out
    rw [hE_eq]
    let lo := Nat.floor (α * (10 : ℝ) ^ h)
    let hi := Nat.ceil (β * (10 : ℝ) ^ h)
    have hsub : (Finset.range (10 ^ h)).filter P_out ⊆ Finset.Ico lo hi := by
      intro c hc
      have hcm := (Finset.mem_filter.mp hc).2
      dsimp only [P_out] at hcm
      rw [lt_div_iff₀ h10pos, div_lt_iff₀ h10pos] at hcm
      refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
      · dsimp [lo]
        have h1 : α * (10 : ℝ) ^ h < ((c + 1 : ℕ) : ℝ) := hcm.1
        have h2 : Nat.floor (α * (10 : ℝ) ^ h) < c + 1 :=
          Nat.floor_lt (mul_nonneg hα h10pos.le) |>.mpr h1
        omega
      · dsimp [hi]
        by_contra hge
        have h1 : (hi : ℝ) ≤ (c : ℝ) := by exact_mod_cast (show hi ≤ c by omega)
        have h2 : β * (10 : ℝ) ^ h ≤ (hi : ℝ) := Nat.le_ceil _
        linarith
    have hcard : ((Finset.range (10 ^ h)).filter P_out).card ≤ hi - lo := by
      simpa [Nat.card_Ico] using Finset.card_le_card hsub
    have hlo_lb : α * (10 : ℝ) ^ h - 1 < (lo : ℝ) := by
      have := Nat.lt_floor_add_one (α * (10 : ℝ) ^ h); linarith
    have hhi_ub : (hi : ℝ) < β * (10 : ℝ) ^ h + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (hα.trans hαβ) h10pos.le)
    have hle_diff : (((Finset.range (10 ^ h)).filter P_out).card : ℝ) ≤ (hi : ℝ) - (lo : ℝ) := by
      have hlo_le_hi : lo ≤ hi := by
        have : (lo : ℝ) ≤ (hi : ℝ) := (Nat.floor_le (mul_nonneg hα h10pos.le)).trans
          ((mul_le_mul_of_nonneg_right hαβ h10pos.le).trans (Nat.le_ceil _))
        exact_mod_cast this
      have : ((hi - lo : ℕ) : ℝ) = (hi : ℝ) - (lo : ℝ) := Nat.cast_sub hlo_le_hi
      rw [← this]; exact_mod_cast hcard
    have hnum : (((Finset.range (10 ^ h)).filter P_out).card : ℝ) ≤ (β - α) * (10 : ℝ) ^ h + 2 := by linarith
    rw [show β - α + 2 / (10 : ℝ) ^ h = ((β - α) * (10 : ℝ) ^ h + 2) / (10 : ℝ) ^ h by
      field_simp [h10pos.ne']]
    exact div_le_div_of_nonneg_right hnum h10pos.le
  have hcnt_lo : ∑ u ∈ E_in, empLaw M h u ≤ (cnt : ℝ) / (M : ℝ) := by
    rw [hsum_emp]
    have hc : ((Finset.range M).filter fun n =>
        (fun j : Fin h => (⟨D (n + j.val), bounded _⟩ : Fin 10)) ∈ E_in).card ≤ cnt :=
      Finset.card_le_card hsub_in
    exact div_le_div_of_nonneg_right (by exact_mod_cast hc) hMpos.le
  have hcnt_hi : (cnt : ℝ) / (M : ℝ) ≤ ∑ u ∈ E_out, empLaw M h u := by
    rw [hsum_emp]
    have hc : cnt ≤ ((Finset.range M).filter fun n =>
        (fun j : Fin h => (⟨D (n + j.val), bounded _⟩ : Fin 10)) ∈ E_out).card :=
      Finset.card_le_card hsub_out
    exact div_le_div_of_nonneg_right (by exact_mod_cast hc) hMpos.le
  have h1 := abs_le.mp (hevent_err E_in)
  have h2 := abs_le.mp (hevent_err E_out)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Unconditional Weyl equidistribution of `n ↦ Int.fract (10^n * a303462Real)` on `[0, 1)`. -/
theorem a303462Real_weyl_equidistributed {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    Filter.Tendsto
      (fun M : ℕ => (((Finset.range M).filter fun n =>
        α ≤ Int.fract ((10 : ℝ) ^ n * a303462Real) ∧
        Int.fract ((10 : ℝ) ^ n * a303462Real) < β).card : ℝ) / (M : ℝ))
      Filter.atTop (nhds (β - α)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Pick `h ≥ 1` with `2 / 10^h < ε / 2`.
  obtain ⟨h₀, hh₀⟩ := exists_nat_gt (4 / ε)
  let h := max h₀ 1
  have hh1 : 1 ≤ h := le_max_right _ _
  have h2pow : 2 / (10 : ℝ) ^ h < ε / 2 := by
    have h1 : (h : ℝ) < (10 : ℝ) ^ h := by
      have : h < 2 ^ h := Nat.lt_two_pow_self
      have : h < 10 ^ h := lt_of_lt_of_le this (Nat.pow_le_pow_left (by decide) h)
      exact_mod_cast this
    have h2 : 4 / ε < (h : ℝ) := lt_of_lt_of_le hh₀ (by exact_mod_cast le_max_left h₀ 1)
    have h3 : 4 / ε < (10 : ℝ) ^ h := h2.trans h1
    rw [div_lt_iff₀ hε] at h3
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hlog : Filter.Tendsto (fun M : ℕ => Real.logb 2 (M : ℝ)) Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun M : ℕ => Real.log (M : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hpos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have heq : (fun M : ℕ => Real.logb 2 (M : ℝ)) = fun M : ℕ => Real.log (M : ℝ) * (Real.log 2)⁻¹ := by
      funext M; rw [Real.logb, div_eq_mul_inv]
    rw [heq]; exact Filter.Tendsto.atTop_mul_const (inv_pos.mpr hpos) h1
  have herr_tend : Filter.Tendsto
      (fun M : ℕ => 2 * Real.sqrt (12500 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ)))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun M : ℕ => 12500 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ))
        Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop hlog
    simpa [Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp h1).const_mul 2
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp herr_tend) (ε / 2) (by linarith)
  refine ⟨max N₀ 2, fun M hM => ?_⟩
  have hM2 : 2 ≤ M := le_trans (le_max_right _ _) hM
  have hMN0 : N₀ ≤ M := le_trans (le_max_left _ _) hM
  have hsm := hN₀ M hMN0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsm
  have hdisc := a303462Real_discrepancy_bound hM2 hh1 hα hαβ hβ
  rw [Real.dist_eq]
  linarith

/-- Exact base-`10^h` normality of the real number `a303462Real` in every power base `10^h`:
for every `h ≥ 1` and every base-`10^h` digit `d < 10^h`, the `q`-th base-`10^h` digit
`⌊(10^h) * Int.fract ((10^h)^q * a303462Real)⌋₊` equals `d` with asymptotic frequency `1 / 10^h`. -/
theorem a303462Real_power_base_normal {h d : ℕ} (hh : 1 ≤ h) (hd : d < 10 ^ h) :
    Filter.Tendsto
      (fun Q : ℕ => (((Finset.range Q).filter fun q =>
        ⌊(10 : ℝ) ^ h * Int.fract (((10 : ℝ) ^ h) ^ q * a303462Real)⌋₊ = d).card : ℝ) / (Q : ℝ))
      Filter.atTop (nhds (1 / (10 : ℝ) ^ h)) := by
  have hnorm := power_base_normality hh (natToWord h d)
  refine hnorm.congr fun Q => ?_
  congr 2
  unfold nonOverlapCount apStartCount
  congr 1; ext q
  simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
  intro _
  rw [← pow_mul, fract_pow_ten_a303462Real, floor_pow_ten_tailReal, Nat.add_zero,
    blockNat_eq_iff hd]

end
end Suffix303
#print axioms Suffix303.a303462Real_irrational
#print axioms Suffix303.a303462Real_discrepancy_bound
#print axioms Suffix303.a303462Real_weyl_equidistributed
#print axioms Suffix303.a303462Real_power_base_normal
