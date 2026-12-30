import HalfCutWindow
import ParityCounts

/-!
# Shell-Density Projection Locks, Complete Strided Fibers, and Hereditary Missing-Shell Growth

Combines half-cut strided batch capture (`HalfCutWindow`), parity start counts (`ParityCounts`),
and Benford prefix-cone exclusion (`PrefixCone`) to prove unconditional global structural laws on
the decimal-shell densities `ρ(n) = |shellAttained n| / (9 * 10^(n - 1))` of OEIS A303462:

* `infinitely_many_cuts_of_parity`: both even (`cut k % 2 = 0`) and odd (`cut k % 2 = 1`) term
  boundaries occur infinitely often.
* `exists_complete_even_len_fiber`: unconditionally, for EVERY `r ≥ 1`, there exists an `r`-digit
  odd-position pattern `v : Fin r → Fin 10` such that ALL `9 * 10^(r - 1)` integers in
  `[10^(2r - 1), 10^(2r))` whose odd-indexed digits equal `v` appear in OEIS A303462.
* `exists_complete_odd_len_fiber`: unconditionally, for EVERY `r ≥ 0`, there exists an `(r + 1)`-digit
  even-position pattern `v : Fin (r + 1) → Fin 10` with `v 0 ≠ 0` such that ALL `10^r` integers in
  `[10^(2r), 10^(2r + 1))` whose even-indexed digits equal `v` appear in OEIS A303462.
* `odd_shell_le_even_len_shell`: for EVERY `r ≥ 1` and `n ≥ 2r + 1`,
  `|oddShellLate n (2r + 1)| * 10^(2r - 1) ≤ |shellAttained (2r)| * 10^(n - 1)`.
* `even_shell_le_odd_len_shell`: for EVERY `r ≥ 0` and `n ≥ 2r + 2`,
  `|evenShellLate n (2r + 2)| * 10^(2r) ≤ |shellAttained (2r + 1)| * 10^(n - 1)`.
* `shell_density_sum_lock`: for EVERY `r₁ ≥ 1`, `r₂ ≥ 0`, and `n ≥ max (2r₁ + 1) (2r₂ + 2)`,
  `shellDensity n ≤ shellDensity (2r₁) + shellDensity (2r₂ + 1) + max(2r₁+1, 2r₂+2) / (9 * 10^(n-1))`.
* `pos_upper_shell_density_implies_uniform_half_lower_density`: positive upper shell density
  `limsup ρ(n) ≥ δ > 0` forces a UNIFORM lower bound `≥ δ / 2` across EVERY even shell `2r`
  (`r ≥ 1`) OR across EVERY odd shell `2r + 1` (`r ≥ 0`).
* `missing_shell_hereditary_growth`: for EVERY `d ≥ 1` and `k ≥ 1`,
  `9 * 10^(k - 1) * |shellMissing d| ≤ |shellMissing (d + k)|`.
* `shell_density_monotonicity_lock`: for EVERY `1 ≤ d < n`,
  `10 * shellDensity n ≤ 1 + 9 * shellDensity d`.
* `shell_density_zero_subseq_caps_limsup`: if `shellDensity d` gets arbitrarily close to `0`, then
  `shellDensity n` is eventually bounded above by `1/10 + ε` for every `ε > 0`.
* `odd_shell_threshold_forces_all_even_len` & `even_shell_threshold_forces_all_odd_len`: explicit
  counting thresholds forcing every `2r`-digit (resp. `(2r + 1)`-digit) integer to appear.
-/

open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

/-- Attained `n`-digit integers appearing at an odd cut `cut k % 2 = 1` with `k ≥ K`. -/
def oddShellLate (n K : ℕ) : Finset ℕ :=
  (Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter fun x =>
    ∃ k : ℕ, K ≤ k ∧ a (k + 1) = x ∧ cut k % 2 = 1

/-- Attained `n`-digit integers appearing at an even cut `cut k % 2 = 0` with `k ≥ K`. -/
def evenShellLate (n K : ℕ) : Finset ℕ :=
  (Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter fun x =>
    ∃ k : ℕ, K ≤ k ∧ a (k + 1) = x ∧ cut k % 2 = 0

/-- Missing `d`-digit positive integers in `[10^(d - 1), 10^d)`. -/
def shellMissing (d : ℕ) : Finset ℕ :=
  (Finset.Ico (10 ^ (d - 1)) (10 ^ d)).filter fun x => ∀ i : ℕ, 1 ≤ i → a i ≠ x

/-- Fractional attained density of the `n`-digit decimal shell `[10^(n - 1), 10^n)`. -/
def shellDensity (n : ℕ) : ℝ :=
  ((shellAttained n).card : ℝ) / (9 * (10 : ℝ) ^ (n - 1))

/-! ## Infinitely many even and odd cuts -/

private lemma growth_bound_1000 : ∀ m : ℕ, 1000 ≤ m → 10 ^ 94 * (m + 2) ^ 29 < 10 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    have h1 : 1000 + 2 ≤ 10 ^ 4 := by decide
    have h2 : 10 ^ 94 * (10 ^ 4) ^ 29 = 10 ^ 210 := by rw [← pow_mul, ← pow_add]
    have h210 : 210 < 1000 := by decide
    have h3 : 10 ^ 210 < 10 ^ 1000 := pow_lt_pow_right₀ (by decide : 1 < 10) h210
    exact lt_of_le_of_lt ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 29)).trans_eq h2) h3
  | succ m hm ih =>
    have hstep : (m + 1 + 2) ^ 29 ≤ 10 * (m + 2) ^ 29 := by
      have hratio : 1000 * (m + 3) ≤ 1001 * (m + 2) := by omega
      have hpow : (1000 * (m + 3)) ^ 29 ≤ (1001 * (m + 2)) ^ 29 :=
        Nat.pow_le_pow_left hratio 29
      rw [mul_pow, mul_pow] at hpow
      have hconst : 1001 ^ 29 ≤ 10 * 1000 ^ 29 := by decide
      have hmul : 1000 ^ 29 * (m + 3) ^ 29 ≤ 1000 ^ 29 * (10 * (m + 2) ^ 29) := by
        calc 1000 ^ 29 * (m + 3) ^ 29 ≤ 1001 ^ 29 * (m + 2) ^ 29 := hpow
          _ ≤ (10 * 1000 ^ 29) * (m + 2) ^ 29 := Nat.mul_le_mul_right _ hconst
          _ = 1000 ^ 29 * (10 * (m + 2) ^ 29) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)
    calc 10 ^ 94 * (m + 1 + 2) ^ 29 ≤ 10 ^ 94 * (10 * (m + 2) ^ 29) :=
          Nat.mul_le_mul_left _ hstep
      _ = 10 * (10 ^ 94 * (m + 2) ^ 29) := by ring
      _ < 10 * 10 ^ m := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 10 ^ (m + 1) := (pow_succ' 10 m).symm

/-- Both even (`par = 0`) and odd (`par = 1`) term-boundary cuts occur infinitely often. -/
theorem infinitely_many_cuts_of_parity (K : ℕ) (par : Fin 2) :
    ∃ k ≥ K, cut k % 2 = par.val := by
  let M := max K 1000
  let N := 10 ^ M
  have h280_le : 280 ≤ M := le_trans (by decide : 280 ≤ 1000) (le_max_right K 1000)
  have hN280 : 10 ^ 280 ≤ N := pow_le_pow_right₀ (by decide : 1 ≤ 10) h280_le
  have hbd := start_parity_lower_bound par hN280
  have hlogN : Nat.log 10 N = M := Nat.log_pow (by decide) M
  rw [hlogN] at hbd
  have hloglog : Nat.log 10 (M + 2) + 2 ≤ M + 2 := by
    have hM1000 : 1000 ≤ M := le_max_right K 1000
    have hlt_pow : M + 2 < 10 ^ M := by
      have h1 : M + 2 ≤ (M + 2) ^ 29 := Nat.le_self_pow (by decide : 29 ≠ 0) (M + 2)
      have h2 : (M + 2) ^ 29 ≤ 10 ^ 94 * (M + 2) ^ 29 := Nat.le_mul_of_pos_left _ (by positivity)
      exact lt_of_le_of_lt (h1.trans h2) (growth_bound_1000 M hM1000)
    have hlt : Nat.log 10 (M + 2) < M :=
      (Nat.log_lt_iff_lt_pow (by decide : 1 < 10) (Nat.succ_ne_zero _)).mpr hlt_pow
    exact Nat.add_le_add_right (Nat.le_of_lt hlt) 2
  have hsp_gt : K < startParityCount N par := by
    by_contra hle
    have hle' : startParityCount N par + 1 ≤ M + 2 :=
      (Nat.add_le_add_right (le_trans (Nat.le_of_not_lt hle) (le_max_left K 1000)) 1).trans (Nat.le_succ _)
    have h52 : 52 * 10 ^ 92 ≤ 10 ^ 94 := by decide
    have hprod : 52 * 10 ^ 92 * (M + 2) * (Nat.log 10 (M + 2) + 2) ^ 27 *
        (startParityCount N par + 1) ≤ 10 ^ 94 * (M + 2) ^ 29 := by
      have h1 : (Nat.log 10 (M + 2) + 2) ^ 27 ≤ (M + 2) ^ 27 :=
        Nat.pow_le_pow_left hloglog 27
      calc 52 * 10 ^ 92 * (M + 2) * (Nat.log 10 (M + 2) + 2) ^ 27 * (startParityCount N par + 1)
          ≤ 10 ^ 94 * (M + 2) * (M + 2) ^ 27 * (M + 2) := by
            apply Nat.mul_le_mul _ hle'
            apply Nat.mul_le_mul _ h1
            exact Nat.mul_le_mul_right _ h52
        _ = 10 ^ 94 * (M + 2) ^ 29 := by ring
    have hlt := growth_bound_1000 M (le_max_right K 1000)
    exact lt_irrefl N (lt_of_le_of_lt (hbd.trans hprod) hlt)
  -- Among the `> K` indices `k < N` with `cut k % 2 = par.val`, at least one has `k ≥ K`.
  let S := (Finset.range N).filter fun k => cut k % 2 = par.val
  have hcard : K < S.card := hsp_gt
  have hnonempty : (S \ Finset.range K).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have hle := (Finset.card_le_card hemp).trans (by simp : (Finset.range K).card ≤ K)
    omega
  obtain ⟨k, hk⟩ := hnonempty
  obtain ⟨hkS, hkK⟩ := Finset.mem_sdiff.mp hk
  have hk_ge : K ≤ k := by
    rw [Finset.mem_range] at hkK; omega
  exact ⟨k, hk_ge, (Finset.mem_filter.mp hkS).2⟩

/-! ## Digit-word encoding/decoding helpers on `[10^(n - 1), 10^n)` -/

private lemma cut_ge_idx (k : ℕ) : k ≤ cut k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hlen : 1 ≤ (W k).length := by
      have hpos : 0 < a (k + 1) := (step k).1.1
      have hne : Nat.digits 10 (a (k + 1)) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
      have hrev : (W k).length = (Nat.digits 10 (a (k + 1))).length := by unfold W word; simp
      rw [hrev]; exact List.length_pos_iff.mpr hne
    have hstep : cut (k + 1) = cut k + (W k).length := by
      unfold cut stream
      rw [terms, ← unroll, tape_add, tape_single, List.length_append]
      rfl
    omega

private lemma word_len_of_mem_Ico {x n : ℕ} (hn : 1 ≤ n)
    (hx : x ∈ Finset.Ico (10 ^ (n - 1)) (10 ^ n)) : (word x).length = n := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hx
  have hx0 : x ≠ 0 := by have := Nat.one_le_pow (n - 1) 10 (by decide); omega
  have h1 : (word x).length = (Nat.digits 10 x).length := by unfold word; simp
  rw [h1, Nat.length_digits 10 x (by decide) hx0]
  have hge : n - 1 ≤ Nat.log 10 x := Nat.le_log_of_pow_le (by decide) hlo
  have hlt : Nat.log 10 x < n := (Nat.log_lt_iff_lt_pow (by decide) hx0).mpr hhi
  omega

private lemma word_getD_lt_ten (x i : ℕ) : (word x).getD i 0 < 10 := by
  by_cases hi : i < (word x).length
  · rw [List.getD_eq_getElem _ _ hi]
    exact Nat.digits_lt_base (by decide) (List.mem_reverse.mp (List.getElem_mem _))
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]; decide

private lemma word_injective_on_pos {x y : ℕ} (h : word x = word y) : x = y := by
  have hdig : Nat.digits 10 x = Nat.digits 10 y := List.reverse_injective h
  have := congrArg (Nat.ofDigits 10) hdig
  simpa [Nat.ofDigits_digits] using this

private lemma word_lead_pos {x : ℕ} (hx : 1 ≤ x) : 1 ≤ (word x).getD 0 0 := by
  have hne : (word x).getD 0 0 ≠ 0 := lead (by omega)
  omega

private def digitVec (n x : ℕ) : Fin n → Fin 10 :=
  fun i => ⟨(word x).getD i.val 0, word_getD_lt_ten x i.val⟩

private lemma digitVec_injOn (n : ℕ) (hn : 1 ≤ n) :
    Set.InjOn (digitVec n) (Finset.Ico (10 ^ (n - 1)) (10 ^ n)) := by
  intro x hx y hy heq
  have hlx : (word x).length = n := word_len_of_mem_Ico hn (Finset.mem_coe.mp hx)
  have hly : (word y).length = n := word_len_of_mem_Ico hn (Finset.mem_coe.mp hy)
  apply word_injective_on_pos
  apply List.ext_getElem (by omega)
  intro i hi1 hi2
  have hfi := congrArg Fin.val (congrFun heq ⟨i, by omega⟩)
  dsimp [digitVec] at hfi
  rw [← List.getD_eq_getElem _ 0 hi1, ← List.getD_eq_getElem _ 0 hi2]
  exact hfi

private def encodeVec (n : ℕ) (d : Fin n → Fin 10) : ℕ :=
  Nat.ofDigits 10 ((List.ofFn fun i : Fin n => (d i).val).reverse)

private lemma word_encodeVec {n : ℕ} (hn : 1 ≤ n) (d : Fin n → Fin 10)
    (h0 : (d ⟨0, by omega⟩).val ≠ 0) :
    word (encodeVec n d) = List.ofFn fun i : Fin n => (d i).val := by
  unfold word encodeVec
  have hdig : Nat.digits 10 (Nat.ofDigits 10 (List.ofFn fun i : Fin n => (d i).val).reverse) =
      (List.ofFn fun i : Fin n => (d i).val).reverse := by
    apply Nat.digits_ofDigits 10 (by decide)
    · intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hx)
      exact (d i).isLt
    · intro hne
      rw [List.getLast_reverse]
      have hhead : (List.ofFn fun i : Fin n => (d i).val).head (by simp [List.ofFn_eq_nil_iff]; omega) =
          (d ⟨0, by omega⟩).val := by
        rw [List.head_eq_getElem_zero, List.getElem_ofFn]
      rw [hhead]; exact h0
  rw [hdig, List.reverse_reverse]

private lemma encodeVec_mem_Ico {n : ℕ} (hn : 1 ≤ n) (d : Fin n → Fin 10)
    (h0 : (d ⟨0, by omega⟩).val ≠ 0) :
    encodeVec n d ∈ Finset.Ico (10 ^ (n - 1)) (10 ^ n) := by
  have hw := word_encodeVec hn d h0
  have hlen : (word (encodeVec n d)).length = n := by rw [hw, List.length_ofFn]
  have hne : encodeVec n d ≠ 0 := by
    intro hz; rw [hz] at hlen; simp [word] at hlen; omega
  have hdig : (Nat.digits 10 (encodeVec n d)).length = n := by simpa [word] using hlen
  have hlog := Nat.length_digits 10 (encodeVec n d) (by decide) hne
  apply Finset.mem_Ico.mpr
  refine ⟨?_, ?_⟩
  · rw [show n - 1 = Nat.log 10 (encodeVec n d) by omega]
    exact Nat.pow_log_le_self 10 hne
  · have hlt := Nat.lt_base_pow_length_digits (b := 10) (by decide : 1 < 10) (m := encodeVec n d)
    rwa [hdig] at hlt

private lemma digitVec_encodeVec {n : ℕ} (hn : 1 ≤ n) (d : Fin n → Fin 10)
    (h0 : (d ⟨0, by omega⟩).val ≠ 0) :
    digitVec n (encodeVec n d) = d := by
  funext i
  apply Fin.ext
  dsimp [digitVec]
  rw [word_encodeVec hn d h0, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt),
    List.getElem_ofFn]

/-! ## Unconditional complete strided fibers in `range(a)` -/

/-- Unconditional complete even-length fiber: for EVERY `r ≥ 1`, there exists an `r`-digit pattern
`v : Fin r → Fin 10` such that ALL `9 * 10^(r - 1)` integers `m ∈ [10^(2r - 1), 10^(2r))` whose
odd-indexed digits equal `v` appear in OEIS A303462. -/
theorem exists_complete_even_len_fiber {r : ℕ} (hr : 1 ≤ r) :
    ∃ v : Fin r → Fin 10, ∀ m ∈ Finset.Ico (10 ^ (2 * r - 1)) (10 ^ (2 * r)),
      (∀ j : Fin r, (word m).getD (2 * j.val + 1) 0 = (v j).val) →
      ∃ i : ℕ, 1 ≤ i ∧ a i = m := by
  obtain ⟨K₁, hK₁⟩ := eventually_gt (10 ^ (2 * r))
  obtain ⟨k, hk, hodd⟩ := infinitely_many_cuts_of_parity (max K₁ (2 * r + 1)) ⟨1, by decide⟩
  have hk1 : K₁ ≤ k := le_trans (le_max_left _ _) hk
  have hcut : 2 * r + 1 ≤ cut k := le_trans (le_max_right _ _) (le_trans hk (cut_ge_idx k))
  have hgt : 10 ^ (2 * r) < a (k + 1) := hK₁ k hk1
  have hW_ge : 2 * r ≤ (W k).length := by
    have ha_ne : a (k + 1) ≠ 0 := by have := (step k).1.1; omega
    have hlog := Nat.length_digits 10 (a (k + 1)) (by decide) ha_ne
    have hge := Nat.le_log_of_pow_le (by decide) (le_of_lt hgt)
    have hW : (W k).length = (Nat.digits 10 (a (k + 1))).length := by unfold W word; simp
    omega
  let v : Fin r → Fin 10 := fun j =>
    ⟨(W k).getD (2 * j.val + 1) 0, word_getD_lt_ten (a (k + 1)) (2 * j.val + 1)⟩
  refine ⟨v, fun m hm hmatch => ?_⟩
  have hm_pos : 1 ≤ m := le_trans (Nat.one_le_pow _ _ (by decide)) (Finset.mem_Ico.mp hm).1
  have hm_len : (word m).length = 2 * r := word_len_of_mem_Ico (by omega) hm
  have hm_lt : m < a (k + 1) := lt_trans (Finset.mem_Ico.mp hm).2 hgt
  obtain ⟨i, _, hi⟩ := odd_cut_self_stride_captures_all hr hcut hodd hW_ge hm_pos hm_len hm_lt
    (fun j => (hmatch j).symm)
  exact ⟨i + 1, by omega, hi⟩

/-- Unconditional complete odd-length fiber: for EVERY `r ≥ 0`, there exists an `(r + 1)`-digit
pattern `v : Fin (r + 1) → Fin 10` with `(v 0).val ≠ 0` such that ALL `10^r` integers
`m ∈ [10^(2r), 10^(2r + 1))` whose even-indexed digits equal `v` appear in OEIS A303462. -/
theorem exists_complete_odd_len_fiber (r : ℕ) :
    ∃ v : Fin (r + 1) → Fin 10, (v ⟨0, Nat.succ_pos r⟩).val ≠ 0 ∧
      ∀ m ∈ Finset.Ico (10 ^ (2 * r)) (10 ^ (2 * r + 1)),
        (∀ j : Fin (r + 1), (word m).getD (2 * j.val) 0 = (v j).val) →
        ∃ i : ℕ, 1 ≤ i ∧ a i = m := by
  obtain ⟨K₁, hK₁⟩ := eventually_gt (10 ^ (2 * r + 1))
  obtain ⟨k, hk, heven⟩ := infinitely_many_cuts_of_parity (max K₁ (2 * r + 2)) ⟨0, by decide⟩
  have hk1 : K₁ ≤ k := le_trans (le_max_left _ _) hk
  have hcut : 2 * r + 2 ≤ cut k := le_trans (le_max_right _ _) (le_trans hk (cut_ge_idx k))
  have hgt : 10 ^ (2 * r + 1) < a (k + 1) := hK₁ k hk1
  have hW_ge : 2 * r + 1 ≤ (W k).length := by
    have ha_ne : a (k + 1) ≠ 0 := by have := (step k).1.1; omega
    have hlog := Nat.length_digits 10 (a (k + 1)) (by decide) ha_ne
    have hge := Nat.le_log_of_pow_le (by decide) (le_of_lt hgt)
    have hW : (W k).length = (Nat.digits 10 (a (k + 1))).length := by unfold W word; simp
    omega
  let v : Fin (r + 1) → Fin 10 := fun j =>
    ⟨(W k).getD (2 * j.val) 0, word_getD_lt_ten (a (k + 1)) (2 * j.val)⟩
  have hv0 : (v ⟨0, Nat.succ_pos r⟩).val ≠ 0 := lead (step k).1.1
  refine ⟨v, hv0, fun m hm hmatch => ?_⟩
  have hm_pos : 1 ≤ m := le_trans (Nat.one_le_pow _ _ (by decide)) (Finset.mem_Ico.mp hm).1
  have hm_len : (word m).length = 2 * r + 1 := word_len_of_mem_Ico (by omega) hm
  have hm_lt : m < a (k + 1) := lt_trans (Finset.mem_Ico.mp hm).2 hgt
  obtain ⟨i, _, hi⟩ := even_cut_self_stride_captures_all hcut heven hW_ge hm_pos hm_len hm_lt
    (fun j => (hmatch j).symm)
  exact ⟨i + 1, by omega, hi⟩

/-! ## Exact fiber counting & shell-density projection locks -/

private lemma card_odd_prefix_fiber_le {n r : ℕ} (hn : 2 * r + 1 ≤ n) (w : Fin r → Fin 10) :
    ((Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter fun x =>
      ∀ j : Fin r, (word x).getD (2 * j.val + 1) 0 = (w j).val).card ≤ 9 * 10 ^ (n - 1 - r) := by
  let fixed : Finset (Fin n) :=
    ({⟨0, by omega⟩} : Finset (Fin n)) ∪
      ((Finset.univ : Finset (Fin r)).image fun j => ⟨2 * j.val + 1, by omega⟩)
  let free : Finset (Fin n) := Finset.univ \ fixed
  have hfixed_card : fixed.card = r + 1 := by
    have hdisj : Disjoint ({⟨0, by omega⟩} : Finset (Fin n))
        ((Finset.univ : Finset (Fin r)).image fun j => (⟨2 * j.val + 1, by omega⟩ : Fin n)) := by
      rw [Finset.disjoint_singleton_left]
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro j h; have := congrArg Fin.val h; dsimp at this; omega
    have hinj : Function.Injective (fun j : Fin r => (⟨2 * j.val + 1, by omega⟩ : Fin n)) := by
      intro j₁ j₂ h; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
      Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    omega
  have hfree_card : free.card = n - 1 - r := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hfixed_card]
    omega
  let φ : ℕ → Fin 9 × (free → Fin 10) := fun x =>
    (⟨((word x).getD 0 0 - 1) % 9, Nat.mod_lt _ (by decide)⟩,
     fun i => digitVec n x i.val)
  have hφ_inj : Set.InjOn φ ((Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter fun x =>
      ∀ j : Fin r, (word x).getD (2 * j.val + 1) 0 = (w j).val) := by
    intro x₁ hx₁ x₂ hx₂ heq
    obtain ⟨hx1I, hx1w⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx₁)
    obtain ⟨hx2I, hx2w⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx₂)
    apply digitVec_injOn n (by omega) hx1I hx2I
    funext i
    by_cases hi0 : i.val = 0
    · have h1pos : 1 ≤ (word x₁).getD 0 0 :=
        word_lead_pos (le_trans (Nat.one_le_pow _ _ (by decide)) (Finset.mem_Ico.mp hx1I).1)
      have h2pos : 1 ≤ (word x₂).getD 0 0 :=
        word_lead_pos (le_trans (Nat.one_le_pow _ _ (by decide)) (Finset.mem_Ico.mp hx2I).1)
      have h1lt : (word x₁).getD 0 0 < 10 := word_getD_lt_ten x₁ 0
      have h2lt : (word x₂).getD 0 0 < 10 := word_getD_lt_ten x₂ 0
      have hfst := congrArg (fun p => p.1.val) heq
      dsimp [φ] at hfst
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hfst
      apply Fin.ext; dsimp [digitVec]; rw [hi0]; omega
    · by_cases hodd_in : i.val < 2 * r ∧ i.val % 2 = 1
      · let j : Fin r := ⟨i.val / 2, by omega⟩
        have hidx : 2 * j.val + 1 = i.val := by dsimp [j]; omega
        apply Fin.ext; dsimp [digitVec]; rw [← hidx, hx1w j, hx2w j]
      · have hmem_free : i ∈ free := by
          rw [Finset.mem_sdiff]
          refine ⟨Finset.mem_univ _, ?_⟩
          simp only [fixed, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
            Finset.mem_univ, true_and, not_or, not_exists]
          refine ⟨fun h => hi0 (congrArg Fin.val h), fun j h => ?_⟩
          have hv := congrArg Fin.val h; dsimp at hv; omega
        exact congrFun (congrArg Prod.snd heq) ⟨i, hmem_free⟩
  calc ((Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter fun x =>
          ∀ j : Fin r, (word x).getD (2 * j.val + 1) 0 = (w j).val).card
      ≤ (Finset.univ : Finset (Fin 9 × (free → Fin 10))).card :=
        Finset.card_le_card_of_injOn φ (fun _ _ => Finset.mem_univ _) hφ_inj
    _ = 9 * 10 ^ (n - 1 - r) := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
          Fintype.card_coe, Fintype.card_fin, hfree_card]

private lemma card_even_prefix_fiber_le {n r : ℕ} (hn : 2 * r + 2 ≤ n) (w : Fin (r + 1) → Fin 10) :
    ((Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter fun x =>
      ∀ j : Fin (r + 1), (word x).getD (2 * j.val) 0 = (w j).val).card ≤ 10 ^ (n - r - 1) := by
  let fixed : Finset (Fin n) :=
    (Finset.univ : Finset (Fin (r + 1))).image fun j => ⟨2 * j.val, by omega⟩
  let free : Finset (Fin n) := Finset.univ \ fixed
  have hfixed_card : fixed.card = r + 1 := by
    have hinj : Function.Injective (fun j : Fin (r + 1) => (⟨2 * j.val, by omega⟩ : Fin n)) := by
      intro j₁ j₂ h; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hfree_card : free.card = n - r - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hfixed_card]
    omega
  let φ : ℕ → (free → Fin 10) := fun x i => digitVec n x i.val
  have hφ_inj : Set.InjOn φ ((Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter fun x =>
      ∀ j : Fin (r + 1), (word x).getD (2 * j.val) 0 = (w j).val) := by
    intro x₁ hx₁ x₂ hx₂ heq
    obtain ⟨hx1I, hx1w⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx₁)
    obtain ⟨hx2I, hx2w⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx₂)
    apply digitVec_injOn n (by omega) hx1I hx2I
    funext i
    by_cases hev_in : i.val ≤ 2 * r ∧ i.val % 2 = 0
    · let j : Fin (r + 1) := ⟨i.val / 2, by omega⟩
      have hidx : 2 * j.val = i.val := by dsimp [j]; omega
      apply Fin.ext; dsimp [digitVec]; rw [← hidx, hx1w j, hx2w j]
    · have hmem_free : i ∈ free := by
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [fixed, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro j h; have hv := congrArg Fin.val h; dsimp at hv; omega
      exact congrFun heq ⟨i, hmem_free⟩
  calc ((Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter fun x =>
          ∀ j : Fin (r + 1), (word x).getD (2 * j.val) 0 = (w j).val).card
      ≤ (Finset.univ : Finset (free → Fin 10)).card :=
        Finset.card_le_card_of_injOn φ (fun _ _ => Finset.mem_univ _) hφ_inj
    _ = 10 ^ (n - r - 1) := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hfree_card]

/-- Odd-cut shell-density projection lock: for EVERY `r ≥ 1` and `n ≥ 2r + 1`,
`|oddShellLate n (2r + 1)| * 10^(2r - 1) ≤ |shellAttained (2r)| * 10^(n - 1)`. -/
theorem odd_shell_le_even_len_shell {r n : ℕ} (hr : 1 ≤ r) (hn : 2 * r + 1 ≤ n) :
    (oddShellLate n (2 * r + 1)).card * 10 ^ (2 * r - 1) ≤
      (shellAttained (2 * r)).card * 10 ^ (n - 1) := by
  let proj : ℕ → (Fin r → Fin 10) := fun x j =>
    ⟨(word x).getD (2 * j.val + 1) 0, word_getD_lt_ten x (2 * j.val + 1)⟩
  let V : Finset (Fin r → Fin 10) := (oddShellLate n (2 * r + 1)).image proj
  -- Upper bound: `|oddShellLate| ≤ |V| * (9 * 10^(n - 1 - r))`.
  have hub : (oddShellLate n (2 * r + 1)).card ≤ V.card * (9 * 10 ^ (n - 1 - r)) := by
    have hsum : (oddShellLate n (2 * r + 1)).card =
        ∑ w ∈ V, ((oddShellLate n (2 * r + 1)).filter fun x => proj x = w).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, V, Finset.mem_image]
        exact ⟨fun hx => ⟨proj x, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
      · intro w₁ _ w₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
    rw [hsum]
    calc ∑ w ∈ V, ((oddShellLate n (2 * r + 1)).filter fun x => proj x = w).card
        ≤ ∑ _w ∈ V, (9 * 10 ^ (n - 1 - r)) := by
          apply Finset.sum_le_sum; intro w _
          have hsub : ((oddShellLate n (2 * r + 1)).filter fun x => proj x = w) ⊆
              (Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter fun x =>
                ∀ j : Fin r, (word x).getD (2 * j.val + 1) 0 = (w j).val := by
            intro x hx
            obtain ⟨hxO, hpx⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxO).1, fun j =>
              congrArg Fin.val (congrFun hpx j)⟩
          exact (Finset.card_le_card hsub).trans (card_odd_prefix_fiber_le hn w)
      _ = V.card * (9 * 10 ^ (n - 1 - r)) := by rw [Finset.sum_const, smul_eq_mul]
  -- Lower bound: `V.card * (9 * 10^(r - 1)) ≤ (shellAttained (2 * r)).card`.
  let build : (Fin r → Fin 10) × Fin 9 × (Fin (r - 1) → Fin 10) → ℕ := fun p =>
    encodeVec (2 * r) fun i =>
      if h0 : i.val = 0 then ⟨p.2.1.val + 1, by omega⟩
      else if hodd : i.val % 2 = 1 then p.1 ⟨i.val / 2, by omega⟩
      else p.2.2 ⟨i.val / 2 - 1, by omega⟩
  have hbuild_mem : ∀ p ∈ V ×ˢ ((Finset.univ : Finset (Fin 9)) ×ˢ (Finset.univ : Finset (Fin (r - 1) → Fin 10))),
      build p ∈ shellAttained (2 * r) := by
    intro p hp
    have hwV : p.1 ∈ V := (Finset.mem_product.mp hp).1
    obtain ⟨x, hxO, hpx⟩ := Finset.mem_image.mp hwV
    obtain ⟨hxI, k, hk_ge, hax, hodd⟩ := Finset.mem_filter.mp hxO
    let d : Fin (2 * r) → Fin 10 := fun i =>
      if h0 : i.val = 0 then ⟨p.2.1.val + 1, by omega⟩
      else if hodd : i.val % 2 = 1 then p.1 ⟨i.val / 2, by omega⟩
      else p.2.2 ⟨i.val / 2 - 1, by omega⟩
    have hd0 : (d ⟨0, by omega⟩).val ≠ 0 := by dsimp [d]; omega
    have hmI : build p ∈ Finset.Ico (10 ^ (2 * r - 1)) (10 ^ (2 * r)) := encodeVec_mem_Ico (by omega) d hd0
    have hm_pos : 1 ≤ build p := le_trans (Nat.one_le_pow _ _ (by decide)) (Finset.mem_Ico.mp hmI).1
    have hm_len : (word (build p)).length = 2 * r := word_len_of_mem_Ico (by omega) hmI
    have hx_ge : 10 ^ (2 * r) ≤ a (k + 1) := by
      rw [hax]
      exact (Nat.pow_le_pow_right (by decide : 1 ≤ 10) (by omega : 2 * r ≤ n - 1)).trans (Finset.mem_Ico.mp hxI).1
    have hm_lt : build p < a (k + 1) := lt_of_lt_of_le (Finset.mem_Ico.mp hmI).2 hx_ge
    have hcut : 2 * r + 1 ≤ cut k := le_trans hk_ge (cut_ge_idx k)
    have hW_ge : 2 * r ≤ (W k).length := by
      have : (W k).length = n := by unfold W; rw [hax]; exact word_len_of_mem_Ico (by omega) hxI
      omega
    have hmatch : ∀ j : Fin r, (W k).getD (2 * j.val + 1) 0 = (word (build p)).getD (2 * j.val + 1) 0 := by
      intro j
      have hL : (W k).getD (2 * j.val + 1) 0 = (p.1 j).val := by
        unfold W; rw [hax]; exact congrArg Fin.val (congrFun hpx j)
      have hR : (word (build p)).getD (2 * j.val + 1) 0 = (p.1 j).val := by
        have hdv := congrArg Fin.val (congrFun (digitVec_encodeVec (by omega) d hd0) ⟨2 * j.val + 1, by omega⟩)
        dsimp [digitVec, d] at hdv
        rw [dif_pos (show (2 * j.val + 1) % 2 = 1 by omega)] at hdv
        have hdiv : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin r) = j := Fin.ext (by dsimp; omega)
        simpa [hdiv] using hdv
      exact hL.trans hR.symm
    obtain ⟨i, _, hi⟩ := odd_cut_self_stride_captures_all hr hcut hodd hW_ge hm_pos hm_len hm_lt hmatch
    exact Finset.mem_filter.mpr ⟨hmI, i + 1, by omega, hi⟩
  let DomOdd := V ×ˢ ((Finset.univ : Finset (Fin 9)) ×ˢ (Finset.univ : Finset (Fin (r - 1) → Fin 10)))
  have hbuild_inj : Set.InjOn build DomOdd := by
    intro p₁ _ p₂ _ heq
    let d₁ : Fin (2 * r) → Fin 10 := fun i =>
      if h0 : i.val = 0 then ⟨p₁.2.1.val + 1, by omega⟩
      else if hodd : i.val % 2 = 1 then p₁.1 ⟨i.val / 2, by omega⟩
      else p₁.2.2 ⟨i.val / 2 - 1, by omega⟩
    let d₂ : Fin (2 * r) → Fin 10 := fun i =>
      if h0 : i.val = 0 then ⟨p₂.2.1.val + 1, by omega⟩
      else if hodd : i.val % 2 = 1 then p₂.1 ⟨i.val / 2, by omega⟩
      else p₂.2.2 ⟨i.val / 2 - 1, by omega⟩
    have hd1 : (d₁ ⟨0, by omega⟩).val ≠ 0 := by dsimp [d₁]; omega
    have hd2 : (d₂ ⟨0, by omega⟩).val ≠ 0 := by dsimp [d₂]; omega
    have hdeq : d₁ = d₂ := by
      rw [← digitVec_encodeVec (by omega) d₁ hd1, ← digitVec_encodeVec (by omega) d₂ hd2]
      exact congrArg (digitVec (2 * r)) heq
    apply Prod.ext
    · funext j
      have h := congrFun hdeq ⟨2 * j.val + 1, by omega⟩
      dsimp [d₁, d₂] at h
      rw [dif_pos (show (2 * j.val + 1) % 2 = 1 by omega),
          dif_pos (show (2 * j.val + 1) % 2 = 1 by omega)] at h
      have hdiv : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin r) = j := Fin.ext (by dsimp; omega)
      simpa [hdiv] using h
    · apply Prod.ext
      · apply Fin.ext
        have h := congrArg Fin.val (congrFun hdeq ⟨0, by omega⟩)
        dsimp [d₁, d₂] at h; omega
      · funext j
        have h := congrFun hdeq ⟨2 * j.val + 2, by omega⟩
        dsimp [d₁, d₂] at h
        have hdiv : (⟨(2 * j.val + 2) / 2 - 1, by omega⟩ : Fin (r - 1)) = j := Fin.ext (by dsimp; omega)
        simpa [hdiv] using h
  have hlb : V.card * (9 * 10 ^ (r - 1)) ≤ (shellAttained (2 * r)).card := by
    have hcard := Finset.card_le_card_of_injOn build (s := DomOdd) hbuild_mem hbuild_inj
    dsimp [DomOdd] at hcard
    rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hcard
    exact hcard
  have hpow_eq : 10 ^ (n - 1 - r) * 10 ^ (2 * r - 1) = 10 ^ (r - 1) * 10 ^ (n - 1) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have h9 : 9 * ((oddShellLate n (2 * r + 1)).card * 10 ^ (2 * r - 1)) ≤
      9 * ((shellAttained (2 * r)).card * 10 ^ (n - 1)) := by
    calc 9 * ((oddShellLate n (2 * r + 1)).card * 10 ^ (2 * r - 1))
        ≤ 9 * ((V.card * (9 * 10 ^ (n - 1 - r))) * 10 ^ (2 * r - 1)) :=
          Nat.mul_le_mul_left 9 (Nat.mul_le_mul_right _ hub)
      _ = 9 * (V.card * 9 * (10 ^ (n - 1 - r) * 10 ^ (2 * r - 1))) := by ring
      _ = 9 * (V.card * 9 * (10 ^ (r - 1) * 10 ^ (n - 1))) := by rw [hpow_eq]
      _ = 9 * ((V.card * (9 * 10 ^ (r - 1))) * 10 ^ (n - 1)) := by ring
      _ ≤ 9 * ((shellAttained (2 * r)).card * 10 ^ (n - 1)) :=
          Nat.mul_le_mul_left 9 (Nat.mul_le_mul_right _ hlb)
  exact Nat.le_of_mul_le_mul_left h9 (by decide)

/-- Even-cut shell-density projection lock: for EVERY `r ≥ 0` and `n ≥ 2r + 2`,
`|evenShellLate n (2r + 2)| * 10^(2r) ≤ |shellAttained (2r + 1)| * 10^(n - 1)`. -/
theorem even_shell_le_odd_len_shell {r n : ℕ} (hn : 2 * r + 2 ≤ n) :
    (evenShellLate n (2 * r + 2)).card * 10 ^ (2 * r) ≤
      (shellAttained (2 * r + 1)).card * 10 ^ (n - 1) := by
  let proj : ℕ → (Fin (r + 1) → Fin 10) := fun x j =>
    ⟨(word x).getD (2 * j.val) 0, word_getD_lt_ten x (2 * j.val)⟩
  let Wset : Finset (Fin (r + 1) → Fin 10) := (evenShellLate n (2 * r + 2)).image proj
  have hub : (evenShellLate n (2 * r + 2)).card ≤ Wset.card * 10 ^ (n - r - 1) := by
    have hsum : (evenShellLate n (2 * r + 2)).card =
        ∑ w ∈ Wset, ((evenShellLate n (2 * r + 2)).filter fun x => proj x = w).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, Wset, Finset.mem_image]
        exact ⟨fun hx => ⟨proj x, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
      · intro w₁ _ w₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
    rw [hsum]
    calc ∑ w ∈ Wset, ((evenShellLate n (2 * r + 2)).filter fun x => proj x = w).card
        ≤ ∑ _w ∈ Wset, 10 ^ (n - r - 1) := by
          apply Finset.sum_le_sum; intro w _
          have hsub : ((evenShellLate n (2 * r + 2)).filter fun x => proj x = w) ⊆
              (Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter fun x =>
                ∀ j : Fin (r + 1), (word x).getD (2 * j.val) 0 = (w j).val := by
            intro x hx
            obtain ⟨hxE, hpx⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxE).1, fun j =>
              congrArg Fin.val (congrFun hpx j)⟩
          exact (Finset.card_le_card hsub).trans (card_even_prefix_fiber_le hn w)
      _ = Wset.card * 10 ^ (n - r - 1) := by rw [Finset.sum_const, smul_eq_mul]
  let build : (Fin (r + 1) → Fin 10) × (Fin r → Fin 10) → ℕ := fun p =>
    encodeVec (2 * r + 1) fun i =>
      if hev : i.val % 2 = 0 then p.1 ⟨i.val / 2, by omega⟩
      else p.2 ⟨i.val / 2, by omega⟩
  have hbuild_mem : ∀ p ∈ Wset ×ˢ (Finset.univ : Finset (Fin r → Fin 10)),
      build p ∈ shellAttained (2 * r + 1) := by
    intro p hp
    have hwW : p.1 ∈ Wset := (Finset.mem_product.mp hp).1
    obtain ⟨x, hxE, hpx⟩ := Finset.mem_image.mp hwW
    obtain ⟨hxI, k, hk_ge, hax, heven⟩ := Finset.mem_filter.mp hxE
    let d : Fin (2 * r + 1) → Fin 10 := fun i =>
      if hev : i.val % 2 = 0 then p.1 ⟨i.val / 2, by omega⟩
      else p.2 ⟨i.val / 2, by omega⟩
    have hd0 : (d ⟨0, by omega⟩).val ≠ 0 := by
      dsimp [d]
      have h0 : (p.1 0).val = (word x).getD 0 0 :=
        (congrArg Fin.val (congrFun hpx 0)).symm
      rw [h0]; exact lead (le_trans (Nat.one_le_pow _ _ (by decide)) (Finset.mem_Ico.mp hxI).1)
    have hmI : build p ∈ Finset.Ico (10 ^ (2 * r)) (10 ^ (2 * r + 1)) := by
      have := encodeVec_mem_Ico (by omega) d hd0
      simpa using this
    have hm_pos : 1 ≤ build p := le_trans (Nat.one_le_pow _ _ (by decide)) (Finset.mem_Ico.mp hmI).1
    have hm_len : (word (build p)).length = 2 * r + 1 := word_len_of_mem_Ico (by omega) (by simpa using hmI)
    have hx_ge : 10 ^ (2 * r + 1) ≤ a (k + 1) := by
      rw [hax]
      exact (Nat.pow_le_pow_right (by decide : 1 ≤ 10) (by omega : 2 * r + 1 ≤ n - 1)).trans (Finset.mem_Ico.mp hxI).1
    have hm_lt : build p < a (k + 1) := lt_of_lt_of_le (Finset.mem_Ico.mp hmI).2 hx_ge
    have hcut : 2 * r + 2 ≤ cut k := le_trans hk_ge (cut_ge_idx k)
    have hW_ge : 2 * r + 1 ≤ (W k).length := by
      have : (W k).length = n := by unfold W; rw [hax]; exact word_len_of_mem_Ico (by omega) hxI
      omega
    have hmatch : ∀ j : Fin (r + 1), (W k).getD (2 * j.val) 0 = (word (build p)).getD (2 * j.val) 0 := by
      intro j
      have hL : (W k).getD (2 * j.val) 0 = (p.1 j).val := by
        unfold W; rw [hax]; exact congrArg Fin.val (congrFun hpx j)
      have hR : (word (build p)).getD (2 * j.val) 0 = (p.1 j).val := by
        have hdv := congrArg Fin.val (congrFun (digitVec_encodeVec (by omega) d hd0) ⟨2 * j.val, by omega⟩)
        dsimp [digitVec, d] at hdv
        rw [dif_pos (by omega)] at hdv
        have hdiv : (2 * j.val) / 2 = j.val := by omega
        simpa [hdiv] using hdv
      exact hL.trans hR.symm
    obtain ⟨i, _, hi⟩ := even_cut_self_stride_captures_all hcut heven hW_ge hm_pos hm_len hm_lt hmatch
    exact Finset.mem_filter.mpr ⟨by simpa using hmI, i + 1, by omega, hi⟩
  let DomEven := Wset ×ˢ (Finset.univ : Finset (Fin r → Fin 10))
  have hbuild_inj : Set.InjOn build DomEven := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hw1 : p₁.1 ∈ Wset := (Finset.mem_product.mp (Finset.mem_coe.mp hp₁)).1
    have hw2 : p₂.1 ∈ Wset := (Finset.mem_product.mp (Finset.mem_coe.mp hp₂)).1
    obtain ⟨x₁, hxE1, hpx1⟩ := Finset.mem_image.mp hw1
    obtain ⟨x₂, hxE2, hpx2⟩ := Finset.mem_image.mp hw2
    let d₁ : Fin (2 * r + 1) → Fin 10 := fun i =>
      if hev : i.val % 2 = 0 then p₁.1 ⟨i.val / 2, by omega⟩ else p₁.2 ⟨i.val / 2, by omega⟩
    let d₂ : Fin (2 * r + 1) → Fin 10 := fun i =>
      if hev : i.val % 2 = 0 then p₂.1 ⟨i.val / 2, by omega⟩ else p₂.2 ⟨i.val / 2, by omega⟩
    have hd1 : (d₁ ⟨0, by omega⟩).val ≠ 0 := by
      dsimp [d₁]
      have h0 := (congrArg Fin.val (congrFun hpx1 0)).symm
      rw [h0]; exact lead (le_trans (Nat.one_le_pow _ _ (by decide)) (Finset.mem_Ico.mp (Finset.mem_filter.mp hxE1).1).1)
    have hd2 : (d₂ ⟨0, by omega⟩).val ≠ 0 := by
      dsimp [d₂]
      have h0 := (congrArg Fin.val (congrFun hpx2 0)).symm
      rw [h0]; exact lead (le_trans (Nat.one_le_pow _ _ (by decide)) (Finset.mem_Ico.mp (Finset.mem_filter.mp hxE2).1).1)
    have hdeq : d₁ = d₂ := by
      rw [← digitVec_encodeVec (by omega) d₁ hd1, ← digitVec_encodeVec (by omega) d₂ hd2]
      exact congrArg (digitVec (2 * r + 1)) heq
    apply Prod.ext
    · funext j
      have h := congrFun hdeq ⟨2 * j.val, by omega⟩
      dsimp [d₁, d₂] at h
      rw [dif_pos (show (2 * j.val) % 2 = 0 by omega), dif_pos (show (2 * j.val) % 2 = 0 by omega)] at h
      have hdiv : (⟨(2 * j.val) / 2, by omega⟩ : Fin (r + 1)) = j := Fin.ext (by dsimp; omega)
      simpa [hdiv] using h
    · funext j
      have h := congrFun hdeq ⟨2 * j.val + 1, by omega⟩
      dsimp [d₁, d₂] at h
      rw [dif_neg (show (2 * j.val + 1) % 2 ≠ 0 by omega), dif_neg (show (2 * j.val + 1) % 2 ≠ 0 by omega)] at h
      have hdiv : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin r) = j := Fin.ext (by dsimp; omega)
      simpa [hdiv] using h
  have hlb : Wset.card * 10 ^ r ≤ (shellAttained (2 * r + 1)).card := by
    have hcard := Finset.card_le_card_of_injOn build (s := DomEven) hbuild_mem hbuild_inj
    dsimp [DomEven] at hcard
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hcard
    exact hcard
  have hpow_eq : 10 ^ (n - r - 1) * 10 ^ (2 * r) = 10 ^ r * 10 ^ (n - 1) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  calc (evenShellLate n (2 * r + 2)).card * 10 ^ (2 * r)
      ≤ (Wset.card * 10 ^ (n - r - 1)) * 10 ^ (2 * r) := Nat.mul_le_mul_right _ hub
    _ = Wset.card * (10 ^ (n - r - 1) * 10 ^ (2 * r)) := by ring
    _ = Wset.card * (10 ^ r * 10 ^ (n - 1)) := by rw [hpow_eq]
    _ = (Wset.card * 10 ^ r) * 10 ^ (n - 1) := by ring
    _ ≤ (shellAttained (2 * r + 1)).card * 10 ^ (n - 1) := Nat.mul_le_mul_right _ hlb

/-- Global shell-density sum lock: for EVERY `r₁ ≥ 1`, `r₂ ≥ 0`, and `n ≥ max (2r₁ + 1) (2r₂ + 2)`,
`shellDensity n ≤ shellDensity (2r₁) + shellDensity (2r₂ + 1) + max (2r₁ + 1) (2r₂ + 2) / (9 * 10^(n - 1))`. -/
theorem shell_density_sum_lock {r₁ r₂ n : ℕ} (hr₁ : 1 ≤ r₁)
    (hn : max (2 * r₁ + 1) (2 * r₂ + 2) ≤ n) :
    shellDensity n ≤ shellDensity (2 * r₁) + shellDensity (2 * r₂ + 1) +
      ((max (2 * r₁ + 1) (2 * r₂ + 2) : ℕ) : ℝ) / (9 * (10 : ℝ) ^ (n - 1)) := by
  let K := max (2 * r₁ + 1) (2 * r₂ + 2)
  have hsub : shellAttained n ⊆
      oddShellLate n (2 * r₁ + 1) ∪ evenShellLate n (2 * r₂ + 2) ∪
      ((Finset.range K).image fun k => a (k + 1)) := by
    intro x hx
    obtain ⟨hxI, i, hi, hai⟩ := Finset.mem_filter.mp hx
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    by_cases hk : k < K
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, hai⟩)
    · apply Finset.mem_union_left
      by_cases hpar : cut k % 2 = 1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxI, k, by dsimp [K] at hk; omega, hai, hpar⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxI, k, by dsimp [K] at hk; omega, hai, by omega⟩)
  have hcard : (shellAttained n).card ≤
      (oddShellLate n (2 * r₁ + 1)).card + (evenShellLate n (2 * r₂ + 2)).card + K := by
    calc (shellAttained n).card
        ≤ (oddShellLate n (2 * r₁ + 1) ∪ evenShellLate n (2 * r₂ + 2) ∪
            ((Finset.range K).image fun k => a (k + 1))).card := Finset.card_le_card hsub
      _ ≤ (oddShellLate n (2 * r₁ + 1) ∪ evenShellLate n (2 * r₂ + 2)).card +
            ((Finset.range K).image fun k => a (k + 1)).card := Finset.card_union_le _ _
      _ ≤ (oddShellLate n (2 * r₁ + 1)).card + (evenShellLate n (2 * r₂ + 2)).card + K := by
          have h1 := Finset.card_union_le (oddShellLate n (2 * r₁ + 1)) (evenShellLate n (2 * r₂ + 2))
          have h2 : ((Finset.range K).image fun k => a (k + 1)).card ≤ K :=
            Finset.card_image_le.trans (by simp)
          omega
  have hodd_proj := odd_shell_le_even_len_shell hr₁ (le_trans (le_max_left _ _) hn)
  have heven_proj := even_shell_le_odd_len_shell (le_trans (le_max_right _ _) hn)
  have hoddR : ((oddShellLate n (2 * r₁ + 1)).card : ℝ) / (9 * (10 : ℝ) ^ (n - 1)) ≤
      shellDensity (2 * r₁) := by
    unfold shellDensity
    have hpos1 : (0 : ℝ) < 9 * (10 : ℝ) ^ (n - 1) := by positivity
    have hpos2 : (0 : ℝ) < 9 * (10 : ℝ) ^ (2 * r₁ - 1) := by positivity
    rw [div_le_div_iff₀ hpos1 hpos2]
    have hcast : ((oddShellLate n (2 * r₁ + 1)).card : ℝ) * (10 : ℝ) ^ (2 * r₁ - 1) ≤
        ((shellAttained (2 * r₁)).card : ℝ) * (10 : ℝ) ^ (n - 1) := by exact_mod_cast hodd_proj
    linarith
  have hevenR : ((evenShellLate n (2 * r₂ + 2)).card : ℝ) / (9 * (10 : ℝ) ^ (n - 1)) ≤
      shellDensity (2 * r₂ + 1) := by
    unfold shellDensity
    have hpos1 : (0 : ℝ) < 9 * (10 : ℝ) ^ (n - 1) := by positivity
    have hpos2 : (0 : ℝ) < 9 * (10 : ℝ) ^ (2 * r₂ + 1 - 1) := by positivity
    rw [div_le_div_iff₀ hpos1 hpos2]
    have hcast : ((evenShellLate n (2 * r₂ + 2)).card : ℝ) * (10 : ℝ) ^ (2 * r₂) ≤
        ((shellAttained (2 * r₂ + 1)).card : ℝ) * (10 : ℝ) ^ (n - 1) := by exact_mod_cast heven_proj
    have hsub2 : 2 * r₂ + 1 - 1 = 2 * r₂ := by omega
    rw [hsub2]; linarith
  have hcardR : ((shellAttained n).card : ℝ) ≤
      ((oddShellLate n (2 * r₁ + 1)).card : ℝ) + ((evenShellLate n (2 * r₂ + 2)).card : ℝ) + (K : ℝ) := by
    exact_mod_cast hcard
  have hpos : (0 : ℝ) < 9 * (10 : ℝ) ^ (n - 1) := by positivity
  calc shellDensity n
      = ((shellAttained n).card : ℝ) / (9 * (10 : ℝ) ^ (n - 1)) := rfl
    _ ≤ (((oddShellLate n (2 * r₁ + 1)).card : ℝ) + ((evenShellLate n (2 * r₂ + 2)).card : ℝ) + (K : ℝ)) /
          (9 * (10 : ℝ) ^ (n - 1)) := div_le_div_of_nonneg_right hcardR hpos.le
    _ = ((oddShellLate n (2 * r₁ + 1)).card : ℝ) / (9 * (10 : ℝ) ^ (n - 1)) +
        ((evenShellLate n (2 * r₂ + 2)).card : ℝ) / (9 * (10 : ℝ) ^ (n - 1)) +
        (K : ℝ) / (9 * (10 : ℝ) ^ (n - 1)) := by ring
    _ ≤ shellDensity (2 * r₁) + shellDensity (2 * r₂ + 1) +
        (K : ℝ) / (9 * (10 : ℝ) ^ (n - 1)) := by linarith

/-- Uniform positive lower density transfer: if `shellDensity n ≥ δ > 0` holds for arbitrarily
large `n`, then EITHER every even-length shell `2r` (`r ≥ 1`) has density `≥ δ / 2`, OR every
odd-length shell `2r + 1` (`r ≥ 0`) has density `≥ δ / 2`. -/
theorem pos_upper_shell_density_implies_uniform_half_lower_density {δ : ℝ} (_hδ : 0 < δ)
    (hinf : ∀ N : ℕ, ∃ n ≥ N, δ ≤ shellDensity n) :
    (∀ r : ℕ, 1 ≤ r → δ / 2 ≤ shellDensity (2 * r)) ∨
    (∀ r : ℕ, δ / 2 ≤ shellDensity (2 * r + 1)) := by
  by_contra hneither
  push Not at hneither
  obtain ⟨⟨r₁, hr₁, hlt₁⟩, ⟨r₂, hlt₂⟩⟩ := hneither
  let η : ℝ := δ - (shellDensity (2 * r₁) + shellDensity (2 * r₂ + 1))
  have hη : 0 < η := by dsimp [η]; linarith
  let K := max (2 * r₁ + 1) (2 * r₂ + 2)
  have htend : Filter.Tendsto (fun n : ℕ => (K : ℝ) / (9 * (10 : ℝ) ^ (n - 1)))
      Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun n : ℕ => ((1 / 10 : ℝ) ^ (n - 1))) Filter.atTop (nhds 0) := by
      have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num : (1 / 10 : ℝ) < 1)
      exact h0.comp (Filter.tendsto_sub_atTop_nat 1)
    have hmul := hpow.const_mul ((K : ℝ) / 9)
    rw [mul_zero] at hmul
    refine hmul.congr fun n => ?_
    rw [one_div, inv_pow]; ring
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hη))
  obtain ⟨n, hn, hdn⟩ := hinf (max N₁ K)
  have hlock := shell_density_sum_lock hr₁ (le_trans (le_max_right N₁ K) hn)
  have hsmall := hN₁ n (le_trans (le_max_left N₁ K) hn)
  dsimp [η] at hsmall
  linarith

/-! ## Hereditary missing-shell growth & `10 ρ(n) ≤ 1 + 9 ρ(d)` monotonicity lock -/

/-- Hereditary missing-shell growth: every missing `d`-digit integer generates `9 * 10^(k - 1)`
pairwise-disjoint missing `(d + k)`-digit integers, so `9 * 10^(k - 1) * |shellMissing d| ≤ |shellMissing (d + k)|`. -/
theorem missing_shell_hereditary_growth {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    9 * 10 ^ (k - 1) * (shellMissing d).card ≤ (shellMissing (d + k)).card := by
  let S := shellMissing d ×ˢ (Finset.Icc 1 9 ×ˢ Finset.range (10 ^ (k - 1)))
  let Φ : ℕ × ℕ × ℕ → ℕ := fun p => (10 * p.1 + p.2.1) * 10 ^ (k - 1) + p.2.2
  have hΦ_mem : ∀ p ∈ S, Φ p ∈ shellMissing (d + k) := by
    intro p hp
    obtain ⟨hm, hcr⟩ := Finset.mem_product.mp hp
    obtain ⟨hc, hr⟩ := Finset.mem_product.mp hcr
    obtain ⟨hmI, hmiss⟩ := Finset.mem_filter.mp hm
    obtain ⟨hmlo, hmhi⟩ := Finset.mem_Ico.mp hmI
    obtain ⟨hc1, hc9⟩ := Finset.mem_Icc.mp hc
    have hrlt : p.2.2 < 10 ^ (k - 1) := Finset.mem_range.mp hr
    have hm_pos : 1 ≤ p.1 := le_trans (Nat.one_le_pow _ _ (by decide)) hmlo
    have hlo_cone : (10 * p.1 + 1) * 10 ^ (k - 1) ≤ Φ p := by
      dsimp [Φ]; have := Nat.mul_le_mul_right (10 ^ (k - 1)) (show 10 * p.1 + 1 ≤ 10 * p.1 + p.2.1 by omega); omega
    have hhi_cone : Φ p < (10 * p.1 + 10) * 10 ^ (k - 1) := by
      dsimp [Φ]
      have h1 : (10 * p.1 + p.2.1 + 1) * 10 ^ (k - 1) ≤ (10 * p.1 + 10) * 10 ^ (k - 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : (10 * p.1 + p.2.1) * 10 ^ (k - 1) + p.2.2 < (10 * p.1 + p.2.1 + 1) * 10 ^ (k - 1) := by
        have hrew : (10 * p.1 + p.2.1 + 1) * 10 ^ (k - 1) = (10 * p.1 + p.2.1) * 10 ^ (k - 1) + 10 ^ (k - 1) := by ring
        omega
      exact lt_of_lt_of_le h2 h1
    have hlo_shell : 10 ^ (d + k - 1) ≤ Φ p := by
      have h1 : 10 ^ d ≤ 10 * p.1 + 1 := by
        have : 10 ^ d = 10 * 10 ^ (d - 1) := by
          conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
        omega
      calc 10 ^ (d + k - 1) = 10 ^ d * 10 ^ (k - 1) := by rw [← pow_add]; congr 1; omega
        _ ≤ (10 * p.1 + 1) * 10 ^ (k - 1) := Nat.mul_le_mul_right _ h1
        _ ≤ Φ p := hlo_cone
    have hhi_shell : Φ p < 10 ^ (d + k) := by
      have h1 : 10 * p.1 + 10 ≤ 10 * 10 ^ d := by omega
      calc Φ p < (10 * p.1 + 10) * 10 ^ (k - 1) := hhi_cone
        _ ≤ (10 * 10 ^ d) * 10 ^ (k - 1) := Nat.mul_le_mul_right _ h1
        _ = 10 ^ (d + k) := by rw [← pow_succ', ← pow_add]; congr 1; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlo_shell, hhi_shell⟩,
      missing_kills_prefix_cone hm_pos hmiss hk hlo_cone hhi_cone⟩
  have hΦ_inj : Set.InjOn Φ S := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hr1 : p₁.2.2 < 10 ^ (k - 1) := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_coe.mp hp₁)).2).2
    have hr2 : p₂.2.2 < 10 ^ (k - 1) := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_coe.mp hp₂)).2).2
    have hc1 := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_coe.mp hp₁)).2).1
    have hc2 := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_coe.mp hp₂)).2).1
    have hpos : 0 < 10 ^ (k - 1) := by positivity
    have hrem : p₁.2.2 = p₂.2.2 := by
      have h1 := congrArg (· % 10 ^ (k - 1)) heq
      dsimp [Φ] at h1
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] at h1
      exact h1
    have hq : 10 * p₁.1 + p₁.2.1 = 10 * p₂.1 + p₂.2.1 := by
      have h1 := congrArg (· / 10 ^ (k - 1)) heq
      dsimp [Φ] at h1
      rw [mul_comm (10 * p₁.1 + p₁.2.1), mul_comm (10 * p₂.1 + p₂.2.1),
        Nat.mul_add_div hpos, Nat.mul_add_div hpos,
        Nat.div_eq_of_lt hr1, Nat.div_eq_of_lt hr2, add_zero, add_zero] at h1
      exact h1
    have hm_eq : p₁.1 = p₂.1 := by omega
    have hc_eq : p₁.2.1 = p₂.2.1 := by omega
    exact Prod.ext hm_eq (Prod.ext hc_eq hrem)
  have hcard := Finset.card_le_card_of_injOn Φ hΦ_mem hΦ_inj
  rw [Finset.card_product, Finset.card_product, Nat.card_Icc, Finset.card_range] at hcard
  have h9 : 9 + 1 - 1 = 9 := by decide
  rw [h9] at hcard
  linarith

private lemma shell_attained_add_missing (d : ℕ) (hd : 1 ≤ d) :
    (shellAttained d).card + (shellMissing d).card = 9 * 10 ^ (d - 1) := by
  have hdisj : Disjoint (shellAttained d) (shellMissing d) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨_, i, hi, hai⟩ := Finset.mem_filter.mp h1
    exact (Finset.mem_filter.mp h2).2 i hi hai
  have hunion : shellAttained d ∪ shellMissing d = Finset.Ico (10 ^ (d - 1)) (10 ^ d) := by
    ext x; simp only [shellAttained, shellMissing, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hx
      by_cases hex : ∃ i : ℕ, 1 ≤ i ∧ a i = x
      · exact Or.inl ⟨hx, hex⟩
      · push Not at hex; exact Or.inr ⟨hx, hex⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Nat.card_Ico]
  have : 10 ^ d = 10 * 10 ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
  omega

/-- Shell-density monotonicity lock: for EVERY `1 ≤ d < n`,
`10 * shellDensity n ≤ 1 + 9 * shellDensity d`. -/
theorem shell_density_monotonicity_lock {d n : ℕ} (hd : 1 ≤ d) (hnd : d + 1 ≤ n) :
    10 * shellDensity n ≤ 1 + 9 * shellDensity d := by
  have hk : 1 ≤ n - d := by omega
  have hgrow := missing_shell_hereditary_growth hd hk
  rw [show d + (n - d) = n by omega] at hgrow
  have hsum_d := shell_attained_add_missing d hd
  have hsum_n := shell_attained_add_missing n (by omega)
  have hpow : 10 ^ (n - d - 1) * (9 * 10 ^ (d - 1)) = 9 * 10 ^ (n - 2) := by
    rw [show 10 ^ (n - d - 1) * (9 * 10 ^ (d - 1)) = 9 * (10 ^ (n - d - 1) * 10 ^ (d - 1)) by ring, ← pow_add]
    congr 2; omega
  have hpow2 : 10 * (9 * 10 ^ (n - 2)) = 9 * 10 ^ (n - 1) := by
    rw [show 10 * (9 * 10 ^ (n - 2)) = 9 * (10 * 10 ^ (n - 2)) by ring, ← pow_succ']
    congr 2; omega
  have hnat : 10 * (shellAttained n).card ≤
      9 * 10 ^ (n - 1) + 9 * 10 ^ (n - d) * (shellAttained d).card := by
    have hpow3 : 10 * (9 * 10 ^ (n - d - 1)) = 9 * 10 ^ (n - d) := by
      rw [show 10 * (9 * 10 ^ (n - d - 1)) = 9 * (10 * 10 ^ (n - d - 1)) by ring, ← pow_succ']
      congr 2; omega
    have hpow4 : 10 ^ (n - d) * 10 ^ (d - 1) = 10 ^ (n - 1) := by rw [← pow_add]; congr 1; omega
    have h1 : 9 * 10 ^ (n - d) * (shellMissing d).card ≤ 10 * (shellMissing n).card := by
      rw [← hpow3, mul_assoc]; exact Nat.mul_le_mul_left 10 hgrow
    have h2 : 9 * 10 ^ (n - d) * (shellAttained d).card + 9 * 10 ^ (n - d) * (shellMissing d).card =
        9 * 9 * 10 ^ (n - 1) := by
      rw [← mul_add, hsum_d]
      calc 9 * 10 ^ (n - d) * (9 * 10 ^ (d - 1))
          = 9 * 9 * (10 ^ (n - d) * 10 ^ (d - 1)) := by ring
        _ = 9 * 9 * 10 ^ (n - 1) := by rw [hpow4]
    omega
  unfold shellDensity
  have hpos_n : (0 : ℝ) < 9 * (10 : ℝ) ^ (n - 1) := by positivity
  have hpos_d : (0 : ℝ) < 9 * (10 : ℝ) ^ (d - 1) := by positivity
  have hnatR : (10 : ℝ) * ((shellAttained n).card : ℝ) ≤
      9 * (10 : ℝ) ^ (n - 1) + 9 * (10 : ℝ) ^ (n - d) * ((shellAttained d).card : ℝ) := by
    exact_mod_cast hnat
  have hpowR : (10 : ℝ) ^ (n - d) * (10 : ℝ) ^ (d - 1) = (10 : ℝ) ^ (n - 1) := by
    rw [← pow_add]; congr 1; omega
  have hdiv := div_le_div_of_nonneg_right hnatR hpos_n.le
  calc 10 * (((shellAttained n).card : ℝ) / (9 * (10 : ℝ) ^ (n - 1)))
      = (10 * ((shellAttained n).card : ℝ)) / (9 * (10 : ℝ) ^ (n - 1)) := by ring
    _ ≤ (9 * (10 : ℝ) ^ (n - 1) + 9 * (10 : ℝ) ^ (n - d) * ((shellAttained d).card : ℝ)) /
        (9 * (10 : ℝ) ^ (n - 1)) := hdiv
    _ = 1 + 9 * (((shellAttained d).card : ℝ) / (9 * (10 : ℝ) ^ (d - 1))) := by
        field_simp [hpos_n.ne', hpos_d.ne']
        rw [← hpowR]; ring

/-- If `shellDensity d` drops arbitrarily close to `0`, then `shellDensity n` is eventually bounded
above by `1 / 10 + ε` for every `ε > 0`. -/
theorem shell_density_zero_subseq_caps_limsup
    (hzero : ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, 1 ≤ d ∧ shellDensity d < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, shellDensity n ≤ 1 / 10 + ε := by
  intro ε hε
  obtain ⟨d, hd, hlt⟩ := hzero ε hε
  refine ⟨d + 1, fun n hn => ?_⟩
  have hlock := shell_density_monotonicity_lock hd hn
  linarith

/-! ## Explicit counting thresholds forcing complete shells -/

/-- If `|oddShellLate n (2r + 1)| > (10^r - 1) * 9 * 10^(n - 1 - r)` for some `n ≥ 2r + 1`, then
EVERY `2r`-digit integer appears in OEIS A303462. -/
theorem odd_shell_threshold_forces_all_even_len {r n : ℕ} (hr : 1 ≤ r) (hn : 2 * r + 1 ≤ n)
    (hbig : (10 ^ r - 1) * (9 * 10 ^ (n - 1 - r)) < (oddShellLate n (2 * r + 1)).card) :
    ∀ m ∈ Finset.Ico (10 ^ (2 * r - 1)) (10 ^ (2 * r)), ∃ i : ℕ, 1 ≤ i ∧ a i = m := by
  let proj : ℕ → (Fin r → Fin 10) := fun x j =>
    ⟨(word x).getD (2 * j.val + 1) 0, word_getD_lt_ten x (2 * j.val + 1)⟩
  let V : Finset (Fin r → Fin 10) := (oddShellLate n (2 * r + 1)).image proj
  have hub : (oddShellLate n (2 * r + 1)).card ≤ V.card * (9 * 10 ^ (n - 1 - r)) := by
    have hsum : (oddShellLate n (2 * r + 1)).card =
        ∑ w ∈ V, ((oddShellLate n (2 * r + 1)).filter fun x => proj x = w).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, V, Finset.mem_image]
        exact ⟨fun hx => ⟨proj x, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
      · intro w₁ _ w₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
    rw [hsum]
    calc ∑ w ∈ V, ((oddShellLate n (2 * r + 1)).filter fun x => proj x = w).card
        ≤ ∑ _w ∈ V, (9 * 10 ^ (n - 1 - r)) := by
          apply Finset.sum_le_sum; intro w _
          have hsub : ((oddShellLate n (2 * r + 1)).filter fun x => proj x = w) ⊆
              (Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter fun x =>
                ∀ j : Fin r, (word x).getD (2 * j.val + 1) 0 = (w j).val := by
            intro x hx
            obtain ⟨hxO, hpx⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxO).1, fun j =>
              congrArg Fin.val (congrFun hpx j)⟩
          exact (Finset.card_le_card hsub).trans (card_odd_prefix_fiber_le hn w)
      _ = V.card * (9 * 10 ^ (n - 1 - r)) := by rw [Finset.sum_const, smul_eq_mul]
  have hV_gt : 10 ^ r - 1 < V.card := by
    by_contra hle
    have := Nat.mul_le_mul_right (9 * 10 ^ (n - 1 - r)) (show V.card ≤ 10 ^ r - 1 by omega)
    omega
  have hV_univ : V = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hle : V.card ≤ 10 ^ r := by
      calc V.card ≤ (Finset.univ : Finset (Fin r → Fin 10)).card := Finset.card_le_univ _
        _ = 10 ^ r := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hpos10 : 1 ≤ 10 ^ r := Nat.one_le_pow _ _ (by decide)
    omega
  intro m hm
  have hmV : proj m ∈ V := by rw [hV_univ]; exact Finset.mem_univ _
  obtain ⟨x, hxO, hpx⟩ := Finset.mem_image.mp hmV
  obtain ⟨hxI, k, hk_ge, hax, hodd⟩ := Finset.mem_filter.mp hxO
  have hm_pos : 1 ≤ m := le_trans (Nat.one_le_pow _ _ (by decide)) (Finset.mem_Ico.mp hm).1
  have hm_len : (word m).length = 2 * r := word_len_of_mem_Ico (by omega) hm
  have hx_ge : 10 ^ (2 * r) ≤ a (k + 1) := by
    rw [hax]
    exact (Nat.pow_le_pow_right (by decide : 1 ≤ 10) (by omega : 2 * r ≤ n - 1)).trans (Finset.mem_Ico.mp hxI).1
  have hm_lt : m < a (k + 1) := lt_of_lt_of_le (Finset.mem_Ico.mp hm).2 hx_ge
  have hcut : 2 * r + 1 ≤ cut k := le_trans hk_ge (cut_ge_idx k)
  have hW_ge : 2 * r ≤ (W k).length := by
    have : (W k).length = n := by unfold W; rw [hax]; exact word_len_of_mem_Ico (by omega) hxI
    omega
  obtain ⟨i, _, hi⟩ := odd_cut_self_stride_captures_all hr hcut hodd hW_ge hm_pos hm_len hm_lt
    (fun j => by unfold W; rw [hax]; exact congrArg Fin.val (congrFun hpx j))
  exact ⟨i + 1, by omega, hi⟩

/-- If `|evenShellLate n (2r + 2)| > (9 * 10^r - 1) * 10^(n - r - 1)` for some `n ≥ 2r + 2`, then
EVERY `(2r + 1)`-digit integer appears in OEIS A303462. -/
theorem even_shell_threshold_forces_all_odd_len {r n : ℕ} (hn : 2 * r + 2 ≤ n)
    (hbig : (9 * 10 ^ r - 1) * 10 ^ (n - r - 1) < (evenShellLate n (2 * r + 2)).card) :
    ∀ m ∈ Finset.Ico (10 ^ (2 * r)) (10 ^ (2 * r + 1)), ∃ i : ℕ, 1 ≤ i ∧ a i = m := by
  let proj : ℕ → (Fin (r + 1) → Fin 10) := fun x j =>
    ⟨(word x).getD (2 * j.val) 0, word_getD_lt_ten x (2 * j.val)⟩
  let Wset : Finset (Fin (r + 1) → Fin 10) := (evenShellLate n (2 * r + 2)).image proj
  let ValidW : Finset (Fin (r + 1) → Fin 10) :=
    Finset.univ.filter fun w => (w 0).val ≠ 0
  have hW_sub : Wset ⊆ ValidW := by
    intro w hw
    obtain ⟨x, hxE, rfl⟩ := Finset.mem_image.mp hw
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp [proj]
    exact lead (le_trans (Nat.one_le_pow _ _ (by decide)) (Finset.mem_Ico.mp (Finset.mem_filter.mp hxE).1).1)
  have hValid_card : ValidW.card = 9 * 10 ^ r := by
    let e : (Fin 9 × (Fin r → Fin 10)) ≃ { w : Fin (r + 1) → Fin 10 // (w 0).val ≠ 0 } :=
      { toFun := fun p =>
          ⟨fun j => if h0 : j.val = 0 then ⟨p.1.val + 1, by omega⟩ else p.2 ⟨j.val - 1, by omega⟩,
           by dsimp; omega⟩
        invFun := fun w =>
          (⟨(w.val 0).val - 1, by have := (w.val 0).isLt; have := w.property; omega⟩,
           fun j => w.val ⟨j.val + 1, by omega⟩)
        left_inv := fun p => by
          apply Prod.ext
          · apply Fin.ext; dsimp
          · funext j; rfl
        right_inv := fun w => by
          apply Subtype.ext; funext j
          by_cases h0 : j.val = 0
          · dsimp; rw [dif_pos h0]; apply Fin.ext; dsimp
            have hj : j = 0 := Fin.ext h0
            rw [hj]; have := w.property; omega
          · dsimp; rw [dif_neg h0]; exact congrArg w.val (Fin.ext (by dsimp; omega)) }
    have h1 : ValidW.card = Fintype.card { w : Fin (r + 1) → Fin 10 // (w 0).val ≠ 0 } := by
      rw [Fintype.card_subtype]
    rw [h1, ← Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hub : (evenShellLate n (2 * r + 2)).card ≤ Wset.card * 10 ^ (n - r - 1) := by
    have hsum : (evenShellLate n (2 * r + 2)).card =
        ∑ w ∈ Wset, ((evenShellLate n (2 * r + 2)).filter fun x => proj x = w).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, Wset, Finset.mem_image]
        exact ⟨fun hx => ⟨proj x, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
      · intro w₁ _ w₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
    rw [hsum]
    calc ∑ w ∈ Wset, ((evenShellLate n (2 * r + 2)).filter fun x => proj x = w).card
        ≤ ∑ _w ∈ Wset, 10 ^ (n - r - 1) := by
          apply Finset.sum_le_sum; intro w _
          have hsub : ((evenShellLate n (2 * r + 2)).filter fun x => proj x = w) ⊆
              (Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter fun x =>
                ∀ j : Fin (r + 1), (word x).getD (2 * j.val) 0 = (w j).val := by
            intro x hx
            obtain ⟨hxE, hpx⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxE).1, fun j =>
              congrArg Fin.val (congrFun hpx j)⟩
          exact (Finset.card_le_card hsub).trans (card_even_prefix_fiber_le hn w)
      _ = Wset.card * 10 ^ (n - r - 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hW_gt : 9 * 10 ^ r - 1 < Wset.card := by
    by_contra hle
    have := Nat.mul_le_mul_right (10 ^ (n - r - 1)) (show Wset.card ≤ 9 * 10 ^ r - 1 by omega)
    omega
  have hW_eq : Wset = ValidW := by
    apply Finset.eq_of_subset_of_card_le hW_sub
    have hpos : 1 ≤ 9 * 10 ^ r := by have := Nat.one_le_pow r 10 (by decide); omega
    rw [hValid_card]; omega
  intro m hm
  have hmV : proj m ∈ ValidW := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp [proj]
    exact lead (le_trans (Nat.one_le_pow _ _ (by decide)) (Finset.mem_Ico.mp hm).1)
  rw [← hW_eq] at hmV
  obtain ⟨x, hxE, hpx⟩ := Finset.mem_image.mp hmV
  obtain ⟨hxI, k, hk_ge, hax, heven⟩ := Finset.mem_filter.mp hxE
  have hm_pos : 1 ≤ m := le_trans (Nat.one_le_pow _ _ (by decide)) (Finset.mem_Ico.mp hm).1
  have hm_len : (word m).length = 2 * r + 1 := word_len_of_mem_Ico (by omega) (by simpa using hm)
  have hx_ge : 10 ^ (2 * r + 1) ≤ a (k + 1) := by
    rw [hax]
    exact (Nat.pow_le_pow_right (by decide : 1 ≤ 10) (by omega : 2 * r + 1 ≤ n - 1)).trans (Finset.mem_Ico.mp hxI).1
  have hm_lt : m < a (k + 1) := lt_of_lt_of_le (Finset.mem_Ico.mp hm).2 hx_ge
  have hcut : 2 * r + 2 ≤ cut k := le_trans hk_ge (cut_ge_idx k)
  have hW_ge : 2 * r + 1 ≤ (W k).length := by
    have : (W k).length = n := by unfold W; rw [hax]; exact word_len_of_mem_Ico (by omega) hxI
    omega
  obtain ⟨i, _, hi⟩ := even_cut_self_stride_captures_all hcut heven hW_ge hm_pos hm_len hm_lt
    (fun j => by unfold W; rw [hax]; exact congrArg Fin.val (congrFun hpx j))
  exact ⟨i + 1, by omega, hi⟩

end
end Suffix303

#print axioms Suffix303.infinitely_many_cuts_of_parity
#print axioms Suffix303.exists_complete_even_len_fiber
#print axioms Suffix303.exists_complete_odd_len_fiber
#print axioms Suffix303.odd_shell_le_even_len_shell
#print axioms Suffix303.even_shell_le_odd_len_shell
#print axioms Suffix303.shell_density_sum_lock
#print axioms Suffix303.pos_upper_shell_density_implies_uniform_half_lower_density
#print axioms Suffix303.missing_shell_hereditary_growth
#print axioms Suffix303.shell_density_monotonicity_lock
#print axioms Suffix303.shell_density_zero_subseq_caps_limsup
#print axioms Suffix303.odd_shell_threshold_forces_all_even_len
#print axioms Suffix303.even_shell_threshold_forces_all_odd_len
