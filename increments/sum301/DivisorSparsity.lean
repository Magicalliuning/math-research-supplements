import PolyLength
import PairRanks

/-!
# Eventual divisor classification, exponential sparsity, and degree-dropping bounds under `10 ∣ a i`
Liuning Peng (@Magicalliuning), with Antigravity (2026-12-29).
Does not modify any previously verified module.

Proves two complementary structural breakthroughs on OEIS A301743:

### Part 1: Complete classification of eventual divisors & exponential sparsity (`m = 3, 7, 9`)
1. **Unconditional `10 ∣ a i` forcing for every eventual divisor `m > 1, m ≠ 3`
   (`greedy_eventual_dvd_forces_div10_or_eq_three`)**:
   On OEIS A301743 (`IsLexEarliest a`), if `∀ i ≥ N, m ∣ a i` with `m > 1`, then
   either `m = 3` or `Nat.lcm m 10 ∣ a i` holds for infinitely many `i`.
   In particular:
   - Eventual `7 ∣ a i` forces `70 ∣ a i` infinitely often (`greedy_dvd_seven_forces_div70`).
   - Eventual `9 ∣ a i` forces `90 ∣ a i` infinitely often (`greedy_dvd_nine_forces_div90`).
   - Eventual `5 ∣ a i` forces `10 ∣ a i` infinitely often (`greedy_dvd_five_forces_div10`).
   - Eventual `2 ∣ a i` forces `10 ∣ a i` infinitely often (`greedy_dvd_two_forces_div10`).
2. **Exponential sparsity & failure of `FullGrowth` under eventual `3 ∣ a i`, `7 ∣ a i`, or `9 ∣ a i`
   (`levels_le_of_tail_digits_in`, `greedy_dvd_seven_levels_le`, `greedy_dvd_nine_levels_le`,
   `greedy_dvd_three_levels_le`, `greedy_dvd_three_seven_nine_not_fullGrowth`)**:
   - Eventual `7 ∣ a i` or `9 ∣ a i` forces `(levels (Set.range a) n).card ≤ S + (n + 1) * 10^(L+1) * 2^n`.
   - Eventual `3 ∣ a i` forces `(levels (Set.range a) n).card ≤ S + (n + 1) * 10^(L+1) * 4^n`.
   - Consequently, `FullGrowth (Set.range a)` unconditionally rules out eventual divisibility
     by `3`, `7`, or `9`.

### Part 2: Degree-dropping polynomial ceilings under eventual `10 ∣ a i`
3. **Adjacent-nonzero exclusion (`no_adj_nz_of_div10`)**: if `∀ i ≥ N, 10 ∣ a i`, then
   below the top `L` digits of every late term `a j`, NO two consecutive base-10 digits
   can both be nonzero (`digit (a j) k = 0 ∨ digit (a j) (k + 1) = 0`).
4. **Universal constant-step zero-run law for sparse integers (`maxZeroRun_add_le_of_no_adj_nz`)**:
   for ANY two positive integers `x, y > 0` satisfying `NoAdjNz L`,
   `maxZeroRun (D (x + y)) ≤ max (maxZeroRun (D x)) (maxZeroRun (D y)) + (2 * L + 3)`,
   completely independent of `carries x y`.
5. **Sharp equal-`v10` increment law (`v10_add_le_succ_of_no_adj_nz`)**: if `x, y` satisfy
   `NoAdjNz L`, `v10 x = v10 y`, and both have `L + 1 < (D (sigPart _)).length`, then
   `v10 (x + y) ≤ v10 x + 1`.
6. **Degree-dropping ceilings on OEIS A301743 under eventual `10 ∣ a i`
   (`div10_linear_zeroRun`, `div10_linear_v10`, `div10_quad_len`)**:
   eventual divisibility by `10` collapses the unconditional `O(n²)` zero-run / `v10`
   and `O(n³)` decimal-length bounds of `PolyLength.lean` by an ENTIRE polynomial degree:
   - `maxZeroRun (D (a n)) = O(n)` (linear),
   - `v10 (a n) = O(n)` (linear),
   - `(D (a n)).length = O(n²)` (quadratic).
-/

namespace Sum301.DivisorSparsity
open OMA.S_oeis_a301743 Sum301.Crossings Sum301.ZeroCost Sum301.Lookahead
open Sum301.QueueCarry Sum301.NonzeroFlow Sum301.QueueBounds Sum301.UnboundedSig
open Sum301.PolyLength Sum301.Transport Sum301.Ends
open scoped Classical

/-! ### Helper digit-indexing lemmas -/

private theorem digit_eq_getElem_digits' {z k : ℕ} (hk : k < (Nat.digits 10 z).length) :
    digit z k = (Nat.digits 10 z)[k]'hk := by
  induction k generalizing z with
  | zero =>
    have hz : 0 < z := by
      by_contra! h0
      have hz0 : z = 0 := Nat.eq_zero_of_le_zero h0
      subst hz0; simp at hk
    simp only [Nat.digits_def' (by decide : 1 < 10) hz, digit, pow_zero, Nat.div_one,
      List.getElem_cons_zero]
  | succ k ih =>
    have hz : 0 < z := by
      by_contra! h0
      have hz0 : z = 0 := Nat.eq_zero_of_le_zero h0
      subst hz0; simp at hk
    have hdef := Nat.digits_def' (by decide : 1 < 10) hz
    have hlt' : k < (Nat.digits 10 (z / 10)).length := by
      rw [hdef, List.length_cons] at hk; omega
    have hshift : digit z (k + 1) = digit (z / 10) k := by
      simp [digit, pow_succ', Nat.div_div_eq_div_mul]
    rw [hshift, ih hlt']
    simp only [hdef, List.getElem_cons_succ]

private theorem digit_eq_getElem_D' {z k : ℕ} (hk : k < (D z).length) :
    digit z k = (D z)[(D z).length - 1 - k]'(by omega) := by
  have hk' : k < (Nat.digits 10 z).length := by simpa [D] using hk
  rw [digit_eq_getElem_digits' hk']
  unfold D
  rw [List.getElem_reverse]
  congr 1
  simp [List.length_reverse]
  omega

private theorem digit_eq_zero_of_ge_len {z k : ℕ} (hk : (D z).length ≤ k) :
    digit z k = 0 := by
  have hlt : z < 10 ^ (D z).length := by
    simpa only [D, List.length_reverse] using
      (Nat.digits_length_le_iff (by decide : 1 < 10) z).mp le_rfl
  have hlt' : z < 10 ^ k := hlt.trans_le (Nat.pow_le_pow_right (by decide) hk)
  simp [digit, Nat.div_eq_of_lt hlt']

private theorem leading_digit_ne_zero' {z : ℕ} (hz : 0 < z) :
    digit z ((D z).length - 1) ≠ 0 := by
  obtain ⟨d, u, hd, hnz⟩ := starts hz
  have hlen : 0 < (D z).length := by rw [hd, List.length_cons]; omega
  rw [digit_eq_getElem_D' (by omega : (D z).length - 1 < (D z).length)]
  simp [hd, hnz]

private theorem digit_mod_pow10 {x k j : ℕ} (hjk : j < k) :
    digit (x % 10 ^ k) j = digit x j := by
  unfold digit
  have hsplit : 10 ^ k = 10 ^ j * (10 * 10 ^ (k - j - 1)) := by
    rw [← pow_succ', ← pow_add]
    congr 1; omega
  rw [hsplit, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_mul_right 10 _)]

private theorem list_eq_rep_zero' {l : List ℕ} (h : ∀ c ∈ l, c = 0) :
    l = List.replicate l.length 0 := by
  induction l with
  | nil => simp
  | cons d t ih =>
    have hd : d = 0 := h d (List.mem_cons_self ..)
    have ht := ih (fun c hc => h c (List.mem_cons_of_mem d hc))
    rw [hd, List.length_cons, List.replicate_succ]
    exact congrArg (0 :: ·) ht

private theorem zero_run_of_digits_zero {x p s : ℕ}
    (hps : p + s ≤ (D x).length)
    (hz : ∀ k, p ≤ k → k < p + s → digit x k = 0) :
    s ≤ maxZeroRun (D x) := by
  let a0 := (D x).length - (p + s)
  let mid := ((D x).drop a0).take s
  have hmid_len : mid.length = s := by
    simp [mid, List.length_take, List.length_drop]; omega
  have hmid_zero : ∀ c ∈ mid, c = 0 := by
    intro c hc
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hc
    have hidx_s : idx < s := by omega
    have hpos_lt : a0 + idx < (D x).length := by omega
    have hget : mid[idx]'hidx = (D x)[a0 + idx]'hpos_lt := by
      simp [mid, List.getElem_take, List.getElem_drop]
    rw [hget]
    let k := (D x).length - 1 - (a0 + idx)
    have hk_range : p ≤ k ∧ k < p + s := by omega
    have hk_lt : k < (D x).length := by omega
    have hd := digit_eq_getElem_D' (z := x) hk_lt
    have hidx_eq : (D x).length - 1 - k = a0 + idx := by omega
    have h0 := hz k hk_range.1 hk_range.2
    rw [hd] at h0
    simpa [hidx_eq] using h0
  have hmid_rep : mid = List.replicate s 0 := by
    have h := list_eq_rep_zero' hmid_zero
    rwa [hmid_len] at h
  have hinf : List.replicate s 0 <:+: D x := by
    refine ⟨(D x).take a0, ((D x).drop a0).drop s, ?_⟩
    rw [← hmid_rep, List.append_assoc, List.take_append_drop, List.take_append_drop]
  exact le_maxZeroRun_of_infix hinf

/-! ### Part 1: Exponential sparsity and complete classification of eventual divisors -/

/-- Numbers below `10^k` all of whose first `k` base-10 digits lie in `Dset`. -/
def digitRestricted (Dset : Finset ℕ) (k : ℕ) : Finset ℕ :=
  (Finset.range (10 ^ k)).filter (fun v => ∀ j < k, digit v j ∈ Dset)

theorem card_digitRestricted_le (Dset : Finset ℕ) (k : ℕ) :
    (digitRestricted Dset k).card ≤ Dset.card ^ k := by
  induction k with
  | zero =>
    have hsub : digitRestricted Dset 0 ⊆ Finset.range 1 := Finset.filter_subset _ _
    exact (Finset.card_le_card hsub).trans (by simp)
  | succ k ih =>
    let U := digitRestricted Dset k ×ˢ Dset
    have hsub : digitRestricted Dset (k + 1) ⊆ U.image (fun z => 10 * z.1 + z.2) := by
      intro v hv
      obtain ⟨hvr, hvd⟩ := Finset.mem_filter.mp hv
      have hv_lt : v < 10 ^ (k + 1) := Finset.mem_range.mp hvr
      have hq_lt : v / 10 < 10 ^ k :=
        (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr (by rw [← pow_succ]; exact hv_lt)
      have hq_mem : v / 10 ∈ digitRestricted Dset k := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq_lt, fun j hj => ?_⟩
        have hshift : digit (v / 10) j = digit v (j + 1) := by
          simp [digit, pow_succ', Nat.div_div_eq_div_mul]
        rw [hshift]
        exact hvd (j + 1) (by omega)
      have hr_mem : v % 10 ∈ Dset := by
        have h0 := hvd 0 (by omega)
        simpa [digit] using h0
      refine Finset.mem_image.mpr ⟨(v / 10, v % 10), Finset.mem_product.mpr ⟨hq_mem, hr_mem⟩, ?_⟩
      omega
    calc
      (digitRestricted Dset (k + 1)).card ≤ (U.image (fun z => 10 * z.1 + z.2)).card :=
        Finset.card_le_card hsub
      _ ≤ U.card := Finset.card_image_le
      _ = (digitRestricted Dset k).card * Dset.card := Finset.card_product _ _
      _ ≤ Dset.card ^ k * Dset.card := Nat.mul_le_mul_right _ ih
      _ = Dset.card ^ (k + 1) := (pow_succ Dset.card k).symm

/-- If every term `a i` (`i ≥ S`) has all decimal digits strictly past position `L`
in a digit set `Dset` containing `0`, then `(levels (Set.range a) n).card` grows at most
like `S + (n + 1) * 10^(L + 1) * Dset.card ^ n`. -/
theorem levels_le_of_tail_digits_in {a : ℕ → ℕ} {S L : ℕ} {Dset : Finset ℕ}
    (h0 : 0 ∈ Dset)
    (htail : ∀ i ≥ S, ∀ p (hp : p < (D (a i)).length), L < p → (D (a i))[p]'hp ∈ Dset)
    (n : ℕ) :
    (levels (Set.range a) n).card ≤ S + (n + 1) * 10 ^ (L + 1) * Dset.card ^ n := by
  let Early := (Finset.range S).image a
  let Code := (Finset.range (n + 1) ×ˢ Finset.range (10 ^ (L + 1))) ×ˢ digitRestricted Dset n
  let decode : (ℕ × ℕ) × ℕ → ℕ := fun z => 10 ^ z.1.1 * z.1.2 + z.2
  have hsub : levels (Set.range a) n ⊆ Early ∪ Code.image decode := by
    intro x hx
    obtain ⟨hx_lt, i, rfl⟩ := at_level.mp hx
    by_cases hi : i < S
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
    · apply Finset.mem_union_right
      have hiS : S ≤ i := by omega
      let len := (D (a i)).length
      have hlen_le : len ≤ n := by
        simpa only [len, D, List.length_reverse] using
          (Nat.digits_length_le_iff (by decide : 1 < 10) (a i)).mpr hx_lt
      let k := len - (L + 1)
      have hk_le : k ≤ n := by omega
      have hpow_k : 0 < 10 ^ k := by positivity
      have ha_lt_len : a i < 10 ^ len := by
        simpa only [len, D, List.length_reverse] using
          (Nat.digits_length_le_iff (by decide : 1 < 10) (a i)).mp le_rfl
      have hu_lt : a i / 10 ^ k < 10 ^ (L + 1) := by
        apply (Nat.div_lt_iff_lt_mul hpow_k).mpr
        rw [← pow_add]
        exact ha_lt_len.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      let v := a i % 10 ^ k
      have hv_lt_k : v < 10 ^ k := Nat.mod_lt _ hpow_k
      have hv_lt_n : v < 10 ^ n := hv_lt_k.trans_le (Nat.pow_le_pow_right (by decide) hk_le)
      have hv_mem : v ∈ digitRestricted Dset n := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv_lt_n, fun j hj => ?_⟩
        by_cases hjk : j < k
        · rw [show v = a i % 10 ^ k from rfl, digit_mod_pow10 hjk,
            digit_eq_getElem_D' (by omega : j < (D (a i)).length)]
          exact htail i hiS ((D (a i)).length - 1 - j) (by omega) (by omega)
        · have hv_lt_j : v < 10 ^ j := hv_lt_k.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
          have hdz : digit v j = 0 := by simp [digit, Nat.div_eq_of_lt hv_lt_j]
          rw [hdz]; exact h0
      refine Finset.mem_image.mpr ⟨((k, a i / 10 ^ k), v),
        Finset.mem_product.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le), Finset.mem_range.mpr hu_lt⟩, hv_mem⟩, ?_⟩
      change 10 ^ k * (a i / 10 ^ k) + a i % 10 ^ k = a i
      rw [Nat.add_comm, Nat.mod_add_div]
  have hEarly : Early.card ≤ S := Finset.card_image_le.trans (by simp)
  have hCode : (Code.image decode).card ≤ (n + 1) * 10 ^ (L + 1) * Dset.card ^ n := by
    refine Finset.card_image_le.trans ?_
    unfold Code
    rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range]
    exact Nat.mul_le_mul_left _ (card_digitRestricted_le Dset n)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hEarly hCode))

/-- Any predicate whose decimal level counts satisfy `O((n + 1) * 4^n)` fails `FullGrowth`. -/
theorem not_fullGrowth_of_four_pow {F : ℕ → Prop} {S C : ℕ}
    (hbound : ∀ n, (levels F n).card ≤ S + (n + 1) * C * 4 ^ n) :
    ¬ FullGrowth F := by
  intro hg
  have hex_m : ∃ m : ℕ, 0 < m ∧ 2 * (S + (m + 1) * C + 1) ≤ 2 ^ m := by
    let K := S + C + 4
    refine ⟨2 * K + 4, by omega, ?_⟩
    have h2K : K < 2 ^ K := Nat.lt_pow_self (by decide : 1 < 2)
    have hsq : K * K < 2 ^ (2 * K) := by
      rw [two_mul, pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt h2K h2K
    have h2m : 16 * (K * K) ≤ 2 ^ (2 * K + 4) := by
      rw [pow_add, show (2 : ℕ) ^ 4 = 16 by decide, Nat.mul_comm _ 16]
      exact Nat.mul_le_mul_left 16 hsq.le
    have hlin : 2 * (S + (2 * K + 4 + 1) * C + 1) ≤ 16 * (K * K) := by
      have hK4 : 4 ≤ K := by unfold K; omega
      have hS : S ≤ K := by unfold K; omega
      have hC : C ≤ K := by unfold K; omega
      nlinarith
    exact hlin.trans h2m
  obtain ⟨m, hm_pos, hcoef⟩ := hex_m
  have hb_gt : 1 < 10 ^ m := Nat.one_lt_pow hm_pos.ne' (by decide)
  obtain ⟨j, hj⟩ := hg (10 ^ m) hb_gt
  have hcard := hj (levels F (m * j)) (fun x hx hF => by
    rw [← pow_mul] at hx
    exact at_level.mpr ⟨hx, hF⟩)
  cases j with
  | zero =>
    have hle1 : (levels F 0).card ≤ 1 := by
      have hsub : levels F 0 ⊆ Finset.range 1 := fun x hx =>
        Finset.mem_range.mpr (by simpa using (at_level.mp hx).1)
      exact (Finset.card_le_card hsub).trans (by simp)
    simp only [Nat.mul_zero, pow_zero] at hcard
    omega
  | succ j =>
    have hlin_j : S + (m * (j + 1) + 1) * C ≤ (S + (m + 1) * C + 1) * (j + 1) := by
      have h1 : m * (j + 1) + 1 ≤ (m + 1) * (j + 1) := by nlinarith
      have h2 : (m * (j + 1) + 1) * C ≤ (m + 1) * (j + 1) * C := Nat.mul_le_mul_right C h1
      nlinarith
    have hpow_base : S + (m + 1) * C + 1 ≤ (S + (m + 1) * C + 1) ^ (j + 1) :=
      Nat.le_self_pow (Nat.succ_ne_zero j) _
    have hj_pow : j + 1 ≤ 2 ^ (j + 1) := (Nat.lt_pow_self (by decide : 1 < 2)).le
    have hfac : S + (m * (j + 1) + 1) * C ≤ (2 ^ m) ^ (j + 1) := by
      calc
        S + (m * (j + 1) + 1) * C ≤ (S + (m + 1) * C + 1) * (j + 1) := hlin_j
        _ ≤ (S + (m + 1) * C + 1) ^ (j + 1) * 2 ^ (j + 1) :=
          Nat.mul_le_mul hpow_base hj_pow
        _ = (2 * (S + (m + 1) * C + 1)) ^ (j + 1) := by rw [← mul_pow, Nat.mul_comm 2]
        _ ≤ (2 ^ m) ^ (j + 1) := Nat.pow_le_pow_left hcoef (j + 1)
    have h8 : 8 ^ m ≤ 10 ^ m - 1 := by
      have hlt : 8 ^ m < 10 ^ m := Nat.pow_lt_pow_left (by decide) hm_pos.ne'
      omega
    have htot : (levels F (m * (j + 1))).card ≤ (10 ^ m - 1) ^ (j + 1) := by
      have h4pos : 1 ≤ 4 ^ (m * (j + 1)) := Nat.one_le_pow _ _ (by decide)
      calc
        (levels F (m * (j + 1))).card
            ≤ S + (m * (j + 1) + 1) * C * 4 ^ (m * (j + 1)) := hbound (m * (j + 1))
        _ ≤ (S + (m * (j + 1) + 1) * C) * 4 ^ (m * (j + 1)) := by
              rw [Nat.add_mul S]
              exact Nat.add_le_add_right (Nat.le_mul_of_pos_right S h4pos) _
        _ ≤ (2 ^ m) ^ (j + 1) * (4 ^ m) ^ (j + 1) := by
              rw [pow_mul]
              exact Nat.mul_le_mul_right _ hfac
        _ = (2 ^ m * 4 ^ m) ^ (j + 1) := (mul_pow _ _ _).symm
        _ = (8 ^ m) ^ (j + 1) := by rw [← mul_pow, show (2 : ℕ) * 4 = 8 by decide]
        _ ≤ (10 ^ m - 1) ^ (j + 1) := Nat.pow_le_pow_left h8 (j + 1)
    exact hcard.not_ge htot

/-- Exponential sparsity `O((n + 1) * 2^n)` under eventual `7 ∣ a i` on OEIS A301743. -/
theorem greedy_dvd_seven_levels_le {a : ℕ → ℕ} (ha : IsLexEarliest a) {N : ℕ}
    (hdvd : ∀ i ≥ N, 7 ∣ a i) :
    let S := max 12 N
    let L := (Finset.range S).sup (fun t => (D (a t)).length)
    ∀ n, (levels (Set.range a) n).card ≤ S + (n + 1) * 10 ^ (L + 1) * 2 ^ n := by
  intro S L n
  have htail := greedy_div3_7_9_tail_digits ha (q := 7) (Or.inr (Or.inl rfl)) hdvd
  let D7 : Finset ℕ := {0, 7}
  have hcard : D7.card = 2 := by decide
  have hmem : ∀ i ≥ S, ∀ p (hp : p < (D (a i)).length), L < p → (D (a i))[p]'hp ∈ D7 := by
    intro i hi p hp hLp
    have h7 := htail i hi p hp hLp
    have hlt10 : (D (a i))[p]'hp < 10 :=
      Nat.digits_lt_base (by decide : 1 < 10) (List.mem_reverse.mp (List.getElem_mem hp))
    obtain ⟨k, hk⟩ := h7
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl <;> simp [D7, hk]
  simpa [hcard] using levels_le_of_tail_digits_in (Dset := D7) (by decide) hmem n

/-- Exponential sparsity `O((n + 1) * 2^n)` under eventual `9 ∣ a i` on OEIS A301743. -/
theorem greedy_dvd_nine_levels_le {a : ℕ → ℕ} (ha : IsLexEarliest a) {N : ℕ}
    (hdvd : ∀ i ≥ N, 9 ∣ a i) :
    let S := max 12 N
    let L := (Finset.range S).sup (fun t => (D (a t)).length)
    ∀ n, (levels (Set.range a) n).card ≤ S + (n + 1) * 10 ^ (L + 1) * 2 ^ n := by
  intro S L n
  have htail := greedy_div3_7_9_tail_digits ha (q := 9) (Or.inr (Or.inr rfl)) hdvd
  let D9 : Finset ℕ := {0, 9}
  have hcard : D9.card = 2 := by decide
  have hmem : ∀ i ≥ S, ∀ p (hp : p < (D (a i)).length), L < p → (D (a i))[p]'hp ∈ D9 := by
    intro i hi p hp hLp
    have h9 := htail i hi p hp hLp
    have hlt10 : (D (a i))[p]'hp < 10 :=
      Nat.digits_lt_base (by decide : 1 < 10) (List.mem_reverse.mp (List.getElem_mem hp))
    obtain ⟨k, hk⟩ := h9
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl <;> simp [D9, hk]
  simpa [hcard] using levels_le_of_tail_digits_in (Dset := D9) (by decide) hmem n

/-- Exponential sparsity `O((n + 1) * 4^n)` under eventual `3 ∣ a i` on OEIS A301743. -/
theorem greedy_dvd_three_levels_le {a : ℕ → ℕ} (ha : IsLexEarliest a) {N : ℕ}
    (hdvd : ∀ i ≥ N, 3 ∣ a i) :
    let S := max 12 N
    let L := (Finset.range S).sup (fun t => (D (a t)).length)
    ∀ n, (levels (Set.range a) n).card ≤ S + (n + 1) * 10 ^ (L + 1) * 4 ^ n := by
  intro S L n
  have htail := greedy_div3_7_9_tail_digits ha (q := 3) (Or.inl rfl) hdvd
  let D3 : Finset ℕ := {0, 3, 6, 9}
  have hcard : D3.card = 4 := by decide
  have hmem : ∀ i ≥ S, ∀ p (hp : p < (D (a i)).length), L < p → (D (a i))[p]'hp ∈ D3 := by
    intro i hi p hp hLp
    have h3 := htail i hi p hp hLp
    have hlt10 : (D (a i))[p]'hp < 10 :=
      Nat.digits_lt_base (by decide : 1 < 10) (List.mem_reverse.mp (List.getElem_mem hp))
    obtain ⟨k, hk⟩ := h3
    have hk3 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk3 with rfl | rfl | rfl | rfl <;> simp [D3, hk]
  simpa [hcard] using levels_le_of_tail_digits_in (Dset := D3) (by decide) hmem n

/-- Eventual divisibility by `3`, `7`, or `9` is incompatible with `FullGrowth (Set.range a)`. -/
theorem greedy_dvd_three_seven_nine_not_fullGrowth {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {q N : ℕ} (hq : q = 3 ∨ q = 7 ∨ q = 9) (hdvd : ∀ i ≥ N, q ∣ a i) :
    ¬ FullGrowth (Set.range a) := by
  rcases hq with rfl | rfl | rfl
  · exact not_fullGrowth_of_four_pow (greedy_dvd_three_levels_le ha hdvd)
  · apply not_fullGrowth_of_four_pow (S := max 12 N)
      (C := 10 ^ ((Finset.range (max 12 N)).sup (fun t => (D (a t)).length) + 1))
    intro n
    exact (greedy_dvd_seven_levels_le ha hdvd n).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) n)) _)
  · apply not_fullGrowth_of_four_pow (S := max 12 N)
      (C := 10 ^ ((Finset.range (max 12 N)).sup (fun t => (D (a t)).length) + 1))
    intro n
    exact (greedy_dvd_nine_levels_le ha hdvd n).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) n)) _)

/-- Eventual `7 ∣ a i` unconditionally forces `70 ∣ a i` infinitely often on OEIS A301743. -/
theorem greedy_dvd_seven_forces_div70 {a : ℕ → ℕ} (ha : IsLexEarliest a) {N : ℕ}
    (hdvd : ∀ i ≥ N, 7 ∣ a i) (M : ℕ) :
    ∃ i ≥ M, 70 ∣ a i := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  let S := max 12 N
  let L := (Finset.range S).sup (fun t => (D (a t)).length)
  obtain ⟨Nbig, hNbig⟩ := late_large hv.2.1 (10 ^ (L + 1))
  let M0 := max (max S M) Nbig
  obtain ⟨i, hi, hne7⟩ := greedy_residue ha 1 7 (by decide) (by decide) M0
  have hiS : S ≤ i := (le_max_left S M).trans ((le_max_left _ Nbig).trans hi)
  have hiM : M ≤ i := (le_max_right S M).trans ((le_max_left _ Nbig).trans hi)
  have hiN : N ≤ i := (le_max_right 12 N).trans hiS
  have hbig : 10 ^ (L + 1) ≤ a i := hNbig i ((le_max_right _ Nbig).trans hi)
  have hlen : L + 1 < (D (a i)).length := by
    simpa only [D, List.length_reverse] using
      (Nat.lt_digits_length_iff (by decide : 1 < 10) (a i)).mpr hbig
  have htail := greedy_div3_7_9_tail_digits ha (q := 7) (Or.inr (Or.inl rfl)) hdvd
    i hiS ((D (a i)).length - 1) (by omega) (by dsimp only [S, L] at hlen ⊢; omega)
  have hlast : digit (a i) 0 = (D (a i))[(D (a i)).length - 1]'(by omega) := by
    simpa using digit_eq_getElem_D' (z := a i) (k := 0) (by omega)
  have hmod7 : 7 ∣ a i % 10 := by
    have h0 : digit (a i) 0 = a i % 10 := by simp [digit]
    rw [← h0, hlast]; exact htail
  have hmod10 : a i % 10 = 0 := by
    have hlt10 : a i % 10 < 10 := Nat.mod_lt _ (by decide)
    have hne7' : a i % 10 ≠ 7 := by simpa using hne7
    obtain ⟨k, hk⟩ := hmod7
    omega
  have h10 : 10 ∣ a i := Nat.dvd_of_mod_eq_zero hmod10
  have h7 : 7 ∣ a i := hdvd i hiN
  refine ⟨i, hiM, ?_⟩
  have hcop : Nat.Coprime 7 10 := by decide
  simpa using hcop.mul_dvd_of_dvd_of_dvd h7 h10

/-- Eventual `9 ∣ a i` unconditionally forces `90 ∣ a i` infinitely often on OEIS A301743. -/
theorem greedy_dvd_nine_forces_div90 {a : ℕ → ℕ} (ha : IsLexEarliest a) {N : ℕ}
    (hdvd : ∀ i ≥ N, 9 ∣ a i) (M : ℕ) :
    ∃ i ≥ M, 90 ∣ a i := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  let S := max 12 N
  let L := (Finset.range S).sup (fun t => (D (a t)).length)
  obtain ⟨Nbig, hNbig⟩ := late_large hv.2.1 (10 ^ (L + 1))
  let M0 := max (max S M) Nbig
  obtain ⟨i, hi, hne9⟩ := greedy_residue ha 1 9 (by decide) (by decide) M0
  have hiS : S ≤ i := (le_max_left S M).trans ((le_max_left _ Nbig).trans hi)
  have hiM : M ≤ i := (le_max_right S M).trans ((le_max_left _ Nbig).trans hi)
  have hiN : N ≤ i := (le_max_right 12 N).trans hiS
  have hbig : 10 ^ (L + 1) ≤ a i := hNbig i ((le_max_right _ Nbig).trans hi)
  have hlen : L + 1 < (D (a i)).length := by
    simpa only [D, List.length_reverse] using
      (Nat.lt_digits_length_iff (by decide : 1 < 10) (a i)).mpr hbig
  have htail := greedy_div3_7_9_tail_digits ha (q := 9) (Or.inr (Or.inr rfl)) hdvd
    i hiS ((D (a i)).length - 1) (by omega) (by dsimp only [S, L] at hlen ⊢; omega)
  have hlast : digit (a i) 0 = (D (a i))[(D (a i)).length - 1]'(by omega) := by
    simpa using digit_eq_getElem_D' (z := a i) (k := 0) (by omega)
  have hmod9 : 9 ∣ a i % 10 := by
    have h0 : digit (a i) 0 = a i % 10 := by simp [digit]
    rw [← h0, hlast]; exact htail
  have hmod10 : a i % 10 = 0 := by
    have hlt10 : a i % 10 < 10 := Nat.mod_lt _ (by decide)
    have hne9' : a i % 10 ≠ 9 := by simpa using hne9
    obtain ⟨k, hk⟩ := hmod9
    omega
  have h10 : 10 ∣ a i := Nat.dvd_of_mod_eq_zero hmod10
  have h9 : 9 ∣ a i := hdvd i hiN
  refine ⟨i, hiM, ?_⟩
  have hcop : Nat.Coprime 9 10 := by decide
  simpa using hcop.mul_dvd_of_dvd_of_dvd h9 h10

/-- Eventual `5 ∣ a i` unconditionally forces `10 ∣ a i` infinitely often on OEIS A301743. -/
theorem greedy_dvd_five_forces_div10 {a : ℕ → ℕ} (ha : IsLexEarliest a) {N : ℕ}
    (hdvd : ∀ i ≥ N, 5 ∣ a i) (M : ℕ) :
    ∃ i ≥ M, 10 ∣ a i := by
  obtain ⟨i, hi, hne5⟩ := greedy_residue ha 1 5 (by decide) (by decide) (max N M)
  have h5 : 5 ∣ a i := hdvd i ((le_max_left N M).trans hi)
  have hne5' : a i % 10 ≠ 5 := by simpa using hne5
  refine ⟨i, (le_max_right N M).trans hi, Nat.dvd_of_mod_eq_zero ?_⟩
  obtain ⟨k, hk⟩ := h5
  omega

/-- Eventual `2 ∣ a i` unconditionally forces `10 ∣ a i` infinitely often on OEIS A301743. -/
theorem greedy_dvd_two_forces_div10 {a : ℕ → ℕ} (ha : IsLexEarliest a) {N : ℕ}
    (hdvd : ∀ i ≥ N, 2 ∣ a i) (M : ℕ) :
    ∃ i ≥ M, 10 ∣ a i := by
  obtain ⟨i, hi, hcase⟩ := escape_positive_even ha (max N M)
  have h2 : 2 ∣ a i := hdvd i ((le_max_left N M).trans hi)
  refine ⟨i, (le_max_right N M).trans hi, ?_⟩
  rcases hcase with h0 | hodd
  · exact Nat.dvd_of_mod_eq_zero h0
  · obtain ⟨k, hk⟩ := h2
    omega

/-- **Complete unconditional eventual-divisor dichotomy for OEIS A301743**:
for EVERY integer `m > 1`, if `m ∣ a i` for all `i ≥ N`, then either `m = 3` or
`Nat.lcm m 10 ∣ a i` holds for infinitely many `i` (so `3` is the UNIQUE eventual
divisor `> 1` that does not unconditionally force `10 ∣ a i` infinitely often). -/
theorem greedy_eventual_dvd_forces_div10_or_eq_three {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {m N : ℕ} (hm : 1 < m) (hdvd : ∀ i ≥ N, m ∣ a i) :
    m = 3 ∨ ∀ M, ∃ i ≥ M, Nat.lcm m 10 ∣ a i := by
  by_cases h2 : 2 ∣ m
  · right
    intro M
    obtain ⟨i, hi, h10⟩ := greedy_dvd_two_forces_div10 ha (fun j hj => h2.trans (hdvd j hj)) (max N M)
    exact ⟨i, (le_max_right N M).trans hi,
      Nat.lcm_dvd (hdvd i ((le_max_left N M).trans hi)) h10⟩
  · by_cases h5 : 5 ∣ m
    · right
      intro M
      obtain ⟨i, hi, h10⟩ := greedy_dvd_five_forces_div10 ha (fun j hj => h5.trans (hdvd j hj)) (max N M)
      exact ⟨i, (le_max_right N M).trans hi,
        Nat.lcm_dvd (hdvd i ((le_max_left N M).trans hi)) h10⟩
    · have hcop : Nat.Coprime m 10 := by
        rw [show (10 : ℕ) = 2 * 5 by decide, Nat.coprime_mul_iff_right]
        exact ⟨Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr h2 |>.symm,
          Nat.Prime.coprime_iff_not_dvd Nat.prime_five |>.mpr h5 |>.symm⟩
      by_cases h10 : 10 ≤ m
      · exfalso
        obtain ⟨i, hi, hnd⟩ := greedy_no_eventually_divisible_coprime10 ha h10 hcop N
        exact hnd (hdvd i hi)
      · have hcases : m = 3 ∨ m = 7 ∨ m = 9 := by omega
        rcases hcases with rfl | rfl | rfl
        · left; rfl
        · right
          intro M
          obtain ⟨i, hi, h70⟩ := greedy_dvd_seven_forces_div70 ha hdvd M
          exact ⟨i, hi, by simpa [show Nat.lcm 7 10 = 70 by decide] using h70⟩
        · right
          intro M
          obtain ⟨i, hi, h90⟩ := greedy_dvd_nine_forces_div90 ha hdvd M
          exact ⟨i, hi, by simpa [show Nat.lcm 9 10 = 90 by decide] using h90⟩

/-! ### Part 2: Degree-dropping polynomial ceilings under eventual `10 ∣ a i` -/

/-- No two adjacent base-10 digits below the top `L` digits of `x` are both nonzero. -/
def NoAdjNz (L x : ℕ) : Prop :=
  ∀ k, k + 1 + L < (D x).length → digit x k = 0 ∨ digit x (k + 1) = 0

/-- Under eventual `10 ∣ a i`, every late term `a j` satisfies `NoAdjNz L (a j)`. -/
theorem no_adj_nz_of_div10 {a : ℕ → ℕ} {r N : ℕ}
    (ha : Valid a) (cut : Guarded a r) (h10 : ∀ i ≥ N, 10 ∣ a i) :
    let L := (D ((Finset.range N).sup a)).length
    ∀ j ≥ max r N, NoAdjNz L (a j) := by
  intro L j hj k hk
  by_contra hboth
  push Not at hboth
  obtain ⟨hk0, hk1⟩ := hboth
  have hlen : k + 1 < (D (a j)).length := by omega
  let p := (D (a j)).length - 1 - k
  have hp_lt : p < (D (a j)).length := by omega
  have hp_gt_L : L < p := by omega
  have hdp_ne : (D (a j))[p]'hp_lt ≠ 0 := by
    have h := digit_eq_getElem_D' (z := a j) (k := k) (by omega)
    simpa [p, h] using hk0
  have hdp1_ne : (D (a j))[p - 1]'(by omega) ≠ 0 := by
    have h := digit_eq_getElem_D' (z := a j) (k := k + 1) hlen
    have heq : (D (a j)).length - 1 - (k + 1) = p - 1 := by omega
    simpa [heq, h] using hk1
  let u := (D (a j)).take p
  have hsplit : D (a j) = u ++ ((D (a j))[p]'hp_lt) :: (D (a j)).drop (p + 1) := by
    have h1 := (List.take_append_drop p (D (a j))).symm
    rw [List.drop_eq_getElem_cons hp_lt] at h1
    exact h1
  have hu_len : u.length = p := by simp [u, List.length_take, min_eq_left hp_lt.le]
  have hu_ne : u ≠ [] := by
    intro hnil; rw [hnil, List.length_nil] at hu_len; omega
  have hnd : ¬ 10 ^ 1 ∣ V u := by
    have hD_u : D (V u) = u := digits_of_prefix_val (ha.1 j) hu_ne hsplit
    have hlast : u[u.length - 1]'(by omega) ≠ 0 := by
      have hget : u[u.length - 1]'(by omega) = (D (a j))[p - 1]'(by omega) := by
        simp [u, List.getElem_take, hu_len]
      rw [hget]; exact hdp1_ne
    have hunit : digit (V u) 0 ≠ 0 := by
      have h := digit_eq_getElem_D' (z := V u) (k := 0) (by rw [hD_u, hu_len]; omega)
      rw [h]
      have hidx : (D (V u)).length - 1 - 0 = u.length - 1 := by rw [hD_u]; omega
      have hget : (D (V u))[(D (V u)).length - 1 - 0]'(by rw [hD_u, hu_len]; omega) =
          u[u.length - 1]'(by omega) := by
        congr 1
      rw [hget]
      exact hlast
    intro hdvd
    simp only [pow_one] at hdvd
    have : digit (V u) 0 = 0 := by simp [digit, Nat.mod_eq_zero_of_dvd hdvd]
    exact hunit this
  have hlen_le := k_sparse_cut_len (k := 1) cut (by simpa using h10) hj (ha.1 j) hdp_ne hu_ne hsplit hnd
  omega

/-- Key carry-death lemma in the common sparse region:
if `x, y` satisfy `NoAdjNz L` and `k + 1 + L < min |D x| |D y|`, then ANY outgoing
carry at position `k` dies immediately at `k + 1` and forces `digit (x + y) (k + 1) = 1`. -/
private theorem carryAt_dies_in_sparse {x y L : ℕ}
    (hx_sp : NoAdjNz L x) (hy_sp : NoAdjNz L y)
    {k : ℕ} (hkx : k + 1 + L < (D x).length) (hky : k + 1 + L < (D y).length)
    (hc : carryAt x y (k + 1) = 1) :
    carryAt x y (k + 2) = 0 ∧ digit (x + y) (k + 1) = 1 := by
  induction k with
  | zero =>
    have h0 := digit_add_carryAt x y 0
    rw [carryAt_zero, hc] at h0
    have hdx_lt : digit x 0 < 10 := Nat.mod_lt _ (by decide)
    have hdy_lt : digit y 0 < 10 := Nat.mod_lt _ (by decide)
    have hdx_ne : digit x 0 ≠ 0 := by omega
    have hdy_ne : digit y 0 ≠ 0 := by omega
    have hdx1 : digit x 1 = 0 := (hx_sp 0 hkx).resolve_left hdx_ne
    have hdy1 : digit y 1 = 0 := (hy_sp 0 hky).resolve_left hdy_ne
    have h1 := digit_add_carryAt x y 1
    rw [hdx1, hdy1, hc] at h1
    change carryAt x y (1 + 1) = 0 ∧ digit (x + y) 1 = 1
    omega
  | succ k ih =>
    have hc_prev0 : carryAt x y (k + 1) = 0 := by
      have hle := carryAt_le_one x y (k + 1)
      by_contra hne
      have h1 : carryAt x y (k + 1) = 1 := by omega
      have hih := (ih (by omega) (by omega) h1).1
      rw [show k + 2 = k + 1 + 1 by omega] at hih
      omega
    have hk_eq := digit_add_carryAt x y (k + 1)
    rw [hc_prev0, hc] at hk_eq
    have hdx_lt : digit x (k + 1) < 10 := Nat.mod_lt _ (by decide)
    have hdy_lt : digit y (k + 1) < 10 := Nat.mod_lt _ (by decide)
    have hdx_ne : digit x (k + 1) ≠ 0 := by omega
    have hdy_ne : digit y (k + 1) ≠ 0 := by omega
    have hdx2 : digit x (k + 2) = 0 := (hx_sp (k + 1) hkx).resolve_left hdx_ne
    have hdy2 : digit y (k + 2) = 0 := (hy_sp (k + 1) hky).resolve_left hdy_ne
    have h2 := digit_add_carryAt x y (k + 2)
    rw [hdx2, hdy2, hc] at h2
    rw [show k + 1 + 2 = k + 2 + 1 by omega, show k + 1 + 1 = k + 2 by omega]
    omega

private theorem maxZeroRun_add_le_of_no_adj_nz_aux {x y L : ℕ}
    (hx : 0 < x) (hy : 0 < y)
    (hx_sp : NoAdjNz L x) (hy_sp : NoAdjNz L y)
    (hlen : (D y).length ≤ (D x).length) :
    maxZeroRun (D (x + y)) ≤ maxZeroRun (D x) + (2 * L + 3) := by
  rw [maxZeroRun_le_iff]
  intro t ⟨u, v, huv⟩
  by_cases ht0 : t = 0
  · subst ht0; omega
  have hu_ne : u ≠ [] := by
    intro hnil
    subst hnil
    obtain ⟨d, s, hd, hnz⟩ := starts (show 0 < x + y by omega)
    rw [← huv, List.nil_append] at hd
    cases t with
    | zero => exact ht0 rfl
    | succ t' =>
      rw [List.replicate_succ, List.cons_append] at hd
      exact hnz (List.cons.inj hd).1.symm
  have hu_pos : 1 ≤ u.length := List.length_pos_iff.mpr hu_ne
  let M := (D (x + y)).length
  have hM_len : M = u.length + t + v.length := by
    have := congrArg List.length huv
    simp only [List.length_append, List.length_replicate] at this
    change (D (x + y)).length = _
    omega
  have hM_le : M ≤ (D x).length + 1 := by
    have h := len_add_le_max_succ x y
    have hmax : max (D x).length (D y).length = (D x).length := max_eq_left hlen
    change (D (x + y)).length ≤ (D x).length + 1
    omega
  let p := v.length
  have hpt_lt : p + t < M := by omega
  have hzero_xy : ∀ k, p ≤ k → k < p + t → digit (x + y) k = 0 := by
    intro k hlo hhi
    rw [digit_eq_getElem_D' (by omega : k < (D (x + y)).length)]
    have hidx_eq : (D (x + y)).length - 1 - k = u.length + (p + t - 1 - k) := by
      change M - 1 - k = _; omega
    have hidx_lt : u.length + (p + t - 1 - k) < (u ++ List.replicate t 0 ++ v).length := by
      simp [List.length_append, List.length_replicate]; omega
    have hget : (D (x + y))[(D (x + y)).length - 1 - k]'(by omega) =
        (u ++ List.replicate t 0 ++ v)[u.length + (p + t - 1 - k)]'hidx_lt := by
      congr 1; exact huv.symm
    rw [hget, List.getElem_append_left (by simp [List.length_replicate]; omega),
      List.getElem_append_right (by omega : u.length ≤ u.length + (p + t - 1 - k)),
      List.getElem_replicate]
  -- Helper: any position `k` with `k + 1 + L < |D y|` and `k, k+1 ∈ [p, p+t)` has `digit x k = 0`.
  have hsparse_zero : ∀ k, p ≤ k → k + 1 < p + t → k + 1 + L < (D y).length →
      digit x k = 0 := by
    intro k hlo hhi hky
    have hc0 : carryAt x y (k + 1) = 0 := by
      have hle := carryAt_le_one x y (k + 1)
      by_contra hne
      have h1 : carryAt x y (k + 1) = 1 := by omega
      have hd1 := (carryAt_dies_in_sparse hx_sp hy_sp (by omega) hky h1).2
      have hz1 := hzero_xy (k + 1) (by omega) hhi
      omega
    have heq := digit_add_carryAt x y k
    have hz0 := hzero_xy k hlo (by omega)
    rw [hc0, hz0] at heq
    omega
  -- Helper: when `(D y).length + L + 1 < (D x).length`, the zero run cannot cover
  -- all three positions `(D y).length - 1`, `(D y).length`, `(D y).length + 1`.
  have hno_cross_top_y : (D y).length + L + 1 < (D x).length →
      p ≤ (D y).length - 1 → p + t ≤ (D y).length + 1 := by
    intro hgap hp_le
    have hDy_pos : 1 ≤ (D y).length := by
      obtain ⟨d, u', hd, _⟩ := starts hy
      rw [hd, List.length_cons]; omega
    by_contra! hbig
    have hz_top := hzero_xy ((D y).length - 1) hp_le (by omega)
    have hlead_y := leading_digit_ne_zero' hy
    have hstep_top := digit_add_carryAt x y ((D y).length - 1)
    rw [show (D y).length - 1 + 1 = (D y).length by omega, hz_top] at hstep_top
    have hc_y : carryAt x y (D y).length = 1 := by
      have hle := carryAt_le_one x y (D y).length
      omega
    have hz_y := hzero_xy (D y).length (by omega) (by omega)
    have hdy_y : digit y (D y).length = 0 := digit_eq_zero_of_ge_len le_rfl
    have hstep_y := digit_add_carryAt x y (D y).length
    rw [hz_y, hdy_y, hc_y] at hstep_y
    have hdx_y_lt : digit x (D y).length < 10 := Nat.mod_lt _ (by decide)
    have hc_y1 : carryAt x y ((D y).length + 1) = 1 := by
      have hle := carryAt_le_one x y ((D y).length + 1)
      omega
    have hdx_y_ne : digit x (D y).length ≠ 0 := by omega
    have hdx_y1 : digit x ((D y).length + 1) = 0 :=
      (hx_sp (D y).length (by omega)).resolve_left hdx_y_ne
    have hdy_y1 : digit y ((D y).length + 1) = 0 := digit_eq_zero_of_ge_len (by omega)
    have hz_y1 := hzero_xy ((D y).length + 1) (by omega) (by omega)
    have hstep_y1 := digit_add_carryAt x y ((D y).length + 1)
    rw [hdx_y1, hdy_y1, hc_y1, hz_y1] at hstep_y1
    omega
  let B := (D y).length - (L + 1)
  by_cases hA : p + t ≤ B + 1
  · -- Subcase A: entire zero run lies inside `[p, B + 1]`; `[p, p + t - 1)` is a zero run of `x`.
    have hrun := zero_run_of_digits_zero (x := x) (p := p) (s := t - 1) (by omega) (fun k hlo hhi =>
      hsparse_zero k hlo (by omega) (by omega))
    omega
  · by_cases hB : p < B
    · -- Subcase B: zero run crosses `B = (D y).length - (L + 1)`.
      have hrun := zero_run_of_digits_zero (x := x) (p := p) (s := B - p) (by omega) (fun k hlo hhi =>
        hsparse_zero k hlo (by omega) (by omega))
      by_cases hgap : (D y).length + L + 1 < (D x).length
      · have htop := hno_cross_top_y hgap (by omega)
        omega
      · omega
    · -- Subcase C: `B ≤ p`.
      by_cases hC1 : p < (D y).length
      · by_cases hgap : (D y).length + L + 1 < (D x).length
        · have htop := hno_cross_top_y hgap (by omega)
          omega
        · omega
      · -- Subcase C2: `(D y).length ≤ p` (above `y`).
        by_cases hcp : carryAt x y p = 0
        · -- No carry enters `[p, p + t)`, and `digit y k = 0` for all `k ≥ p`,
          -- so `digit x k = 0` for all `k ∈ [p, p + t)`.
          have hzero_above : ∀ j, j < t → carryAt x y (p + j) = 0 ∧ digit x (p + j) = 0 := by
            intro j
            induction j with
            | zero =>
              intro hj
              have hstep := digit_add_carryAt x y p
              have hdy := digit_eq_zero_of_ge_len (z := y) (k := p) (by omega)
              have hdz := hzero_xy p le_rfl (by omega)
              rw [hcp, hdy, hdz] at hstep
              have hdx_lt : digit x p < 10 := Nat.mod_lt _ (by decide)
              simp only [Nat.add_zero]
              exact ⟨hcp, by omega⟩
            | succ j ih =>
              intro hj
              have hprev := ih (by omega)
              have hstep_prev := digit_add_carryAt x y (p + j)
              have hdy_prev := digit_eq_zero_of_ge_len (z := y) (k := p + j) (by omega)
              have hdz_prev := hzero_xy (p + j) (by omega) (by omega)
              rw [hprev.1, hprev.2, hdy_prev, hdz_prev] at hstep_prev
              have hc_next : carryAt x y (p + (j + 1)) = 0 := by
                rw [show p + (j + 1) = p + j + 1 by omega]; omega
              have hstep := digit_add_carryAt x y (p + (j + 1))
              have hdy := digit_eq_zero_of_ge_len (z := y) (k := p + (j + 1)) (by omega)
              have hdz := hzero_xy (p + (j + 1)) (by omega) (by omega)
              rw [hc_next, hdy, hdz] at hstep
              have hdx_lt : digit x (p + (j + 1)) < 10 := Nat.mod_lt _ (by decide)
              exact ⟨hc_next, by omega⟩
          have hDx_pos : 1 ≤ (D x).length := by
            obtain ⟨d, u', hd, _⟩ := starts hx
            rw [hd, List.length_cons]; omega
          have hpt_le_Dx : p + t ≤ (D x).length := by
            by_contra! hgt
            have heq : p + t - 1 = (D x).length - 1 := by omega
            have h0 := (hzero_above (t - 1) (by omega)).2
            rw [show p + (t - 1) = (D x).length - 1 by omega] at h0
            exact leading_digit_ne_zero' hx h0
          have hrun := zero_run_of_digits_zero (x := x) (p := p) (s := t) hpt_le_Dx
            (fun k hlo hhi => by
              have h0 := (hzero_above (k - p) (by omega)).2
              rwa [show p + (k - p) = k by omega] at h0)
          omega
        · -- `carryAt x y p = 1` above `y`.
          have hcp1 : carryAt x y p = 1 := by
            have hle := carryAt_le_one x y p; omega
          by_cases hnear : p + 1 + L < (D x).length
          · -- Cannot have `t ≥ 2`: `digit x p = 9` forces `digit x (p + 1) = 0`, so `digit (x+y) (p+1) = 1`.
            by_contra! hbig
            have hstep0 := digit_add_carryAt x y p
            have hdy0 := digit_eq_zero_of_ge_len (z := y) (k := p) (by omega)
            have hdz0 := hzero_xy p le_rfl (by omega)
            rw [hcp1, hdy0, hdz0] at hstep0
            have hdx0_lt : digit x p < 10 := Nat.mod_lt _ (by decide)
            have hc1 : carryAt x y (p + 1) = 1 := by
              have hle := carryAt_le_one x y (p + 1); omega
            have hdx0_ne : digit x p ≠ 0 := by omega
            have hdx1 : digit x (p + 1) = 0 := (hx_sp p hnear).resolve_left hdx0_ne
            have hdy1 := digit_eq_zero_of_ge_len (z := y) (k := p + 1) (by omega)
            have hdz1 := hzero_xy (p + 1) (by omega) (by omega)
            have hstep1 := digit_add_carryAt x y (p + 1)
            rw [hdx1, hdy1, hc1, hdz1] at hstep1
            omega
          · omega

/-- **Universal constant-step zero-run addition law for `10`-sparse integers**:
if `x, y > 0` both satisfy `NoAdjNz L`, then
`maxZeroRun (D (x + y)) ≤ max (maxZeroRun (D x)) (maxZeroRun (D y)) + (2 * L + 3)`,
completely independent of the number of carries! -/
theorem maxZeroRun_add_le_of_no_adj_nz {x y L : ℕ}
    (hx : 0 < x) (hy : 0 < y)
    (hx_sp : NoAdjNz L x) (hy_sp : NoAdjNz L y) :
    maxZeroRun (D (x + y)) ≤ max (maxZeroRun (D x)) (maxZeroRun (D y)) + (2 * L + 3) := by
  rcases le_total (D y).length (D x).length with hle | hle
  · exact (maxZeroRun_add_le_of_no_adj_nz_aux hx hy hx_sp hy_sp hle).trans
      (Nat.add_le_add_right (le_max_left _ _) _)
  · have h := maxZeroRun_add_le_of_no_adj_nz_aux hy hx hy_sp hx_sp hle
    rw [Nat.add_comm y x] at h
    exact h.trans (Nat.add_le_add_right (le_max_right _ _) _)

/-- Sharp equal-`v10` increment law for `10`-sparse integers:
if `x, y > 0` satisfy `NoAdjNz L`, have equal trailing-zero valuation `v10 x = v10 y = v`,
and both have `(D (sigPart _)).length > L + 1`, then `v10 (x + y) ≤ v + 1`. -/
theorem v10_add_le_succ_of_no_adj_nz {x y L : ℕ}
    (hx : 0 < x) (hy : 0 < y)
    (hx_sp : NoAdjNz L x) (hy_sp : NoAdjNz L y)
    (hv_eq : v10 x = v10 y)
    (hsx : L + 1 < (D (sigPart x)).length) (hsy : L + 1 < (D (sigPart y)).length) :
    v10 (x + y) ≤ v10 x + 1 := by
  let v := v10 x
  have hvx := v10_exact hx
  have hvy := v10_exact hy
  have hlen_x : (D x).length = (D (sigPart x)).length + v := by
    have := congrArg List.length (digits_eq_sigPart_append_zeros hx)
    simpa [List.length_append, List.length_replicate] using this
  have hlen_y : (D y).length = (D (sigPart y)).length + v := by
    have := congrArg List.length (digits_eq_sigPart_append_zeros hy)
    rw [← hv_eq] at this
    simpa [List.length_append, List.length_replicate] using this
  have hvx_mod : x % 10 ^ v = 0 := Nat.mod_eq_zero_of_dvd hvx.1
  have hvy1 : 10 ^ v ∣ y := by simpa only [v, hv_eq] using hvy.1
  have hvy_mod : y % 10 ^ v = 0 := Nat.mod_eq_zero_of_dvd hvy1
  have hcv : carryAt x y v = 0 := by simp [carryAt, hvx_mod, hvy_mod]
  have hdx_ne : digit x v ≠ 0 := by
    change (x / 10 ^ v) % 10 ≠ 0
    exact sigPart_mod_ten_ne_zero hx
  have hdy_ne : digit y v ≠ 0 := by
    change (y / 10 ^ v) % 10 ≠ 0
    rw [show v = v10 y from hv_eq]
    exact sigPart_mod_ten_ne_zero hy
  by_contra! hgt
  have hxy_dvd : 10 ^ (v + 2) ∣ x + y :=
    (Nat.pow_dvd_pow 10 (show v + 2 ≤ v10 (x + y) by omega)).trans
      (v10_exact (show 0 < x + y by omega)).1
  have hz_v : digit (x + y) v = 0 := by
    have hd : 10 ^ (v + 1) ∣ x + y := (Nat.pow_dvd_pow 10 (by omega)).trans hxy_dvd
    obtain ⟨q, hq⟩ := hd
    unfold digit
    rw [hq, pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
    simp
  have hz_v1 : digit (x + y) (v + 1) = 0 := by
    obtain ⟨q, hq⟩ := hxy_dvd
    unfold digit
    rw [hq, pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
    simp
  have hstep_v := digit_add_carryAt x y v
  rw [hcv, hz_v] at hstep_v
  have hc_v1 : carryAt x y (v + 1) = 1 := by
    have hle := carryAt_le_one x y (v + 1)
    omega
  have hdx_v1 : digit x (v + 1) = 0 := (hx_sp v (by omega)).resolve_left hdx_ne
  have hdy_v1 : digit y (v + 1) = 0 := (hy_sp v (by omega)).resolve_left hdy_ne
  have hstep_v1 := digit_add_carryAt x y (v + 1)
  rw [hdx_v1, hdy_v1, hc_v1, hz_v1] at hstep_v1
  omega

/-- Single-step constant-additive ceiling for `sumZeroRun` on OEIS A301743 under eventual `10 ∣ a i`. -/
theorem div10_sumZeroRun_step {a : ℕ → ℕ} (ha : IsLexEarliest a) {N : ℕ}
    (h10 : ∀ i ≥ N, 10 ∣ a i) :
    let S := max 12 N
    let L := (D ((Finset.range N).sup a)).length
    ∀ n ≥ S, sumZeroRun a (n + 1) ≤ sumZeroRun a n + (2 * L + 3) := by
  intro S L n hn
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  have hsp := no_adj_nz_of_div10 hv (Inventory.guards ha hv) h10
  unfold sumZeroRun
  rw [Finset.range_add_one, Finset.sup_insert, max_le_iff]
  refine ⟨?_, Nat.le_add_right _ _⟩
  have hadd := maxZeroRun_add_le_of_no_adj_nz (hv.1 n) (hv.1 (n + 1))
    (hsp n hn) (hsp (n + 1) (by omega))
  have han : maxZeroRun (D (a n)) ≤ sumZeroRun a n := by
    have hprev := term_zeroRun_le_sumZeroRun ha (n := n - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hprev
    exact hprev.trans (Finset.sup_mono (Finset.range_mono (by omega)))
  have han1 : maxZeroRun (D (a (n + 1))) ≤ sumZeroRun a n :=
    term_zeroRun_le_sumZeroRun ha (by omega)
  exact hadd.trans (Nat.add_le_add_right (max_le han han1) _)

/-- **Degree-dropping linear zero-run ceiling under eventual `10 ∣ a i`**:
if `∀ i ≥ N, 10 ∣ a i`, then `maxZeroRun (D (a n))` grows at most LINEARLY in `n`
(dropping from the unconditional `O(n²)` ceiling of `PolyLength.lean`). -/
theorem div10_linear_zeroRun {a : ℕ → ℕ} (ha : IsLexEarliest a) {N : ℕ}
    (h10 : ∀ i ≥ N, 10 ∣ a i) :
    ∃ C0 C1 : ℕ, ∀ n : ℕ, maxZeroRun (D (a n)) ≤ C0 + C1 * n := by
  let S := max 12 N
  let L := (D ((Finset.range N).sup a)).length
  let C1 := 2 * L + 3
  let M_early := (Finset.range (S + 1)).sup (fun i => maxZeroRun (D (a i)))
  let C0 := max M_early (sumZeroRun a S)
  refine ⟨C0, C1, ?_⟩
  have hsum_lin : ∀ k : ℕ, sumZeroRun a (S + k) ≤ C0 + C1 * k := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.add_zero, Nat.mul_zero]
      exact le_max_right _ _
    | succ k ih =>
      rw [show S + (k + 1) = (S + k) + 1 by omega]
      have hstep := div10_sumZeroRun_step ha h10 (S + k) (by omega)
      have hmul : C1 * (k + 1) = C1 * k + C1 := by ring
      omega
  intro n
  by_cases hn : n ≤ S
  · have hle : maxZeroRun (D (a n)) ≤ M_early :=
      Finset.le_sup (f := fun i => maxZeroRun (D (a i))) (Finset.mem_range.mpr (by omega))
    exact hle.trans ((le_max_left _ _).trans (Nat.le_add_right _ _))
  · have h1 := term_zeroRun_le_sumZeroRun ha (n := n - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h1
    have h2 := hsum_lin (n - 1 - S)
    rw [show S + (n - 1 - S) = n - 1 by omega] at h2
    have hmul : C1 * (n - 1 - S) ≤ C1 * n := Nat.mul_le_mul_left C1 (by omega)
    omega

/-- **Degree-dropping linear `v10` ceiling under eventual `10 ∣ a i`**:
if `∀ i ≥ N, 10 ∣ a i`, then `v10 (a n) = O(n)` (dropping from `O(n²)`). -/
theorem div10_linear_v10 {a : ℕ → ℕ} (ha : IsLexEarliest a) {N : ℕ}
    (h10 : ∀ i ≥ N, 10 ∣ a i) :
    ∃ C0 C1 : ℕ, ∀ n : ℕ, v10 (a n) ≤ C0 + C1 * n := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  obtain ⟨C0, C1, hzr⟩ := div10_linear_zeroRun ha h10
  exact ⟨C0, C1, fun n => (v10_le_maxZeroRun (hv.1 n)).trans (hzr n)⟩

/-- **Degree-dropping quadratic decimal-length ceiling under eventual `10 ∣ a i`**:
if `∀ i ≥ N, 10 ∣ a i`, then `(D (a n)).length = O(n²)` (dropping from `O(n³)`). -/
theorem div10_quad_len {a : ℕ → ℕ} (ha : IsLexEarliest a) {N : ℕ}
    (h10 : ∀ i ≥ N, 10 ∣ a i) :
    ∃ C0 C1 : ℕ, ∀ n : ℕ, (D (a n)).length ≤ (n + 1) * (C0 + C1 * n + 1) := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  obtain ⟨C0, C1, hzr⟩ := div10_linear_zeroRun ha h10
  refine ⟨C0, C1, fun n => ?_⟩
  have hhead : ∀ d s, D (a n) = d :: s → d ≠ 0 := by
    intro d s hd
    obtain ⟨d0, u0, hd0, hnz⟩ := starts (hv.1 n)
    rw [hd0] at hd
    exact (List.cons.inj hd).1 ▸ hnz
  have hlen := length_le_nz_mul_maxZeroRun_succ (D (a n)) hhead
  rw [← nz_eq_D] at hlen
  exact hlen.trans (Nat.mul_le_mul (greedy_nz_le_index_all ha n) (Nat.add_le_add_right (hzr n) 1))

end Sum301.DivisorSparsity
