import Repunits
/-!
# Unconditional Exponential Family of Zero-Interleaved Integers in OEIS A303462

Proves that the zero-run obstruction kills the even-start-parity branch in the
iterated-lifting contradiction completely (since `Erasure.next (stream (q + 1)) ≠ 0`
forbids `cut (q + 1)` from being even inside a block of zeros), while every even-length
positive integer whose odd-indexed decimal digits are all `0` automatically satisfies
`Erasure.next (stream (q + 1) ++ word m) = 1 ≠ 0` at every odd boundary `cut (q + 1)`.

Consequently, with **no parity disjunction** and zero computation:

* `even_len_odd_zeros_attained`: every positive integer `m` with even decimal length
  whose odd-indexed decimal digits (`1, 3, 5, ...`) are all `0` appears unconditionally
  in OEIS A303462.
* `expandZero_attained`: for every positive integer `n ≥ 1`, inserting a `0` after
  every decimal digit of `n` (`10, 20, ..., 90, 1000, 1010, ..., 102030, ...`) produces
  a term of OEIS A303462.
* `odd_pow_ten_attained`: every odd power of ten `10 ^ (2 * k + 1)` appears in A303462.
* `ten_mul_digit_attained`: `10, 20, ..., 90` all appear in A303462.
* `explicit_sqrt_attained_card`: for every `k ≥ 1`, at least `10 ^ k - 1` explicitly
  constructed positive integers below `10 ^ (2 * k)` appear in OEIS A303462.
* `two_digit_pair_attained`: combining with `Repunits.either_even_or_odd_const_attained`,
  for any digits `a, b ∈ {1..9}`, at least one of `10 * a + b` and `10 * b + a` appears
  unconditionally in OEIS A303462.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

/-- Every positive integer `m` of even decimal length whose odd-indexed decimal digits
(`1, 3, 5, ...`) are all `0` appears unconditionally in OEIS A303462. -/
theorem even_len_odd_zeros_attained {m : ℕ} (hm : 1 ≤ m)
    (heven : (word m).length % 2 = 0)
    (hzeros : ∀ t < (word m).length, t % 2 = 1 → (word m).getD t 0 = 0) :
    ∃ i ≥ 1, a i = m := by
  by_contra hmiss
  push Not at hmiss
  let Mmax : ℕ := m + 1
  let Dmax : ℕ := (word m).length + 1
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (divergent.eventually (Filter.eventually_ge_atTop Mmax))
  let K₀ := max K₁ (Dmax + 1)
  have hK₀_val : ∀ k ≥ K₀, Mmax ≤ a (k + 1) := fun k hk => hK₁ k (le_trans (le_max_left _ _) hk)
  have hK₀_cut : ∀ k ≥ K₀, Dmax < cut k := fun k hk => by
    have hk1 : Dmax + 1 ≤ k := le_trans (le_max_right _ _) hk
    have : k ≤ cut k := longer_tape k
    omega
  -- Initial zero run of length `r₀ = B + 10` via `Suffix.every_suffix`.
  let B := 2 * cut K₀ + 2 * Dmax + 10
  let r₀ := B + 10
  obtain ⟨i₀, _, o₀, ho₀, hw₀⟩ := every_suffix r₀ (fun _ => 0) (fun _ => by decide) 0
  let x₀ := cut i₀ + o₀
  have hx₀_eq : ∀ t < r₀, D (x₀ + t) = 0 := by
    intro t ht
    dsimp [x₀]
    rw [Nat.add_assoc, digit i₀ (o₀ + t) (by omega), hw₀ t ht]
  -- Iterated lifting: construct runs of `0` of exponential length `≥ B + 10 * 2^j`
  -- at position `≤ 2^j * (x₀ + 2 * cut K₀)`, with an actual term `i` at step `j + 1`.
  have hiter : ∀ j : ℕ, ∃ x r : ℕ,
      B + 10 * 2 ^ j ≤ r ∧
      x + 2 * cut K₀ ≤ 2 ^ j * (x₀ + 2 * cut K₀) ∧
      (∀ t < r, D (x + t) = 0) ∧
      (1 ≤ j → ∃ i : ℕ, i < 2 ^ j * (x₀ + 2 * cut K₀) ∧ r ≤ (W i).length) := by
    intro j; induction j with
    | zero =>
      exact ⟨x₀, r₀, by dsimp [r₀]; omega, by omega, hx₀_eq, fun h => by omega⟩
    | succ j ih =>
      obtain ⟨xj, rj, hrj_ge, hxj_le, hxj_eq, _⟩ := ih
      let xt := max xj (cut K₀)
      let rt := rj - (xt - xj)
      have hxt_sub : xt - xj ≤ cut K₀ := by dsimp [xt]; omega
      have hrt_ge : rj - cut K₀ ≤ rt := by dsimp [rt]; omega
      have hxt_eq : ∀ t < rt, D (xt + t) = 0 := fun t ht => by
        have := hxj_eq ((xt - xj) + t) (by dsimp [rt] at ht; omega)
        rwa [show xj + (xt - xj + t) = xt + t by dsimp [xt]; omega] at this
      obtain ⟨q, hqlo, hqhi⟩ := locate (2 * xt)
      have hq1_ge : K₀ ≤ q + 1 := by
        by_contra hlt
        have hle : cut (q + 1) ≤ cut K₀ := mono.monotone (by omega)
        have hxt_ge : cut K₀ ≤ xt := le_max_right _ _
        have hcut_pos : 0 < cut K₀ := by have := hK₀_cut K₀ le_rfl; omega
        omega
      -- No term boundary `cut (q + 1)` can land inside `(2 * xt, 2 * (xt + rt - Dmax - 1)]`.
      have hfar : 2 * (xt + rt - Dmax - 1) < cut (q + 1) := by
        by_contra hnear
        push Not at hnear
        let y := (cut (q + 1) + 1) / 2
        have hy_gt : xt < y := by dsimp [y]; omega
        have hD_y : ∀ u ≤ Dmax, D (y + u) = 0 := fun u hu => by
          have := hxt_eq ((y - xt) + u) (by dsimp [y, B] at *; omega)
          rwa [show xt + (y - xt + u) = y + u by omega] at this
        have hcut_gtD : Dmax < cut (q + 1) := hK₀_cut (q + 1) hq1_ge
        by_cases hpar : cut (q + 1) % 2 = 0
        · -- Even `cut (q + 1) = 2 * y` is impossible because `D y = 0` violates `Erasure.next ≠ 0`!
          have hnext : Erasure.next (stream (q + 1)) ≠ 0 := (good (q + 1)).2
          rw [Erasure.next] at hnext
          have hne_s : 0 < (stream (q + 1)).length ∧ (stream (q + 1)).length % 2 = 0 := by
            change 0 < cut (q + 1) ∧ cut (q + 1) % 2 = 0; omega
          rw [if_pos hne_s] at hnext
          have hget : (stream (q + 1)).getD ((stream (q + 1)).length / 2) 0 = D y := by
            change (stream (q + 1)).getD (cut (q + 1) / 2) 0 = D y
            rw [stable (by omega)]
            congr 1; dsimp [y]; omega
          rw [hget] at hnext
          exact hnext (hD_y 0 (by omega))
        · -- Odd `cut (q + 1) = 2 * y - 1`: `m` fits `stream (q + 1)` automatically!
          have hm_len : (word m).length < Dmax := by dsimp [Dmax]; omega
          have hfits : Fits (stream (q + 1)) m := by
            constructor
            · intro u hu
              rw [List.length_append] at hu
              change 2 * u < cut (q + 1) + (word m).length at hu
              rw [List.getD_append _ _ _ u (by change u < cut (q + 1); omega)]
              by_cases hu0 : 2 * u < cut (q + 1)
              · rw [List.getD_append _ _ _ _ hu0]
                exact (good (q + 1)).1.2.2 u hu0
              · rw [List.getD_append_right _ _ _ _ (by change cut (q + 1) ≤ 2 * u; omega),
                  stable (by omega)]
                change (word m).getD (2 * u - cut (q + 1)) 0 = D u
                rw [hzeros (2 * u - cut (q + 1)) (by omega) (by omega)]
                have huy : y ≤ u := by dsimp [y]; omega
                have hleD : u - y ≤ Dmax := by dsimp [y]; omega
                rw [show u = y + (u - y) by omega, hD_y (u - y) hleD]
            · rw [Erasure.next]
              have hodd_tot : ¬(0 < (stream (q + 1) ++ word m).length ∧
                  (stream (q + 1) ++ word m).length % 2 = 0) := by
                rw [List.length_append]
                change ¬(0 < cut (q + 1) + (word m).length ∧ (cut (q + 1) + (word m).length) % 2 = 0)
                omega
              rw [if_neg hodd_tot]; decide
          have hlt_a : m < a (q + 1 + 1) :=
            lt_of_lt_of_le (by dsimp [Mmax]; omega) (hK₀_val (q + 1) hq1_ge)
          obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (earlier hm hfits hlt_a)
          have ha_eq : a (i + 1) = m := by
            have eq := terms_getD_eq_a (n := i + 1) (N := q + 1) (by omega) (by rw [terms_length] at hi; omega)
            rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi, he] at eq
            exact eq.symm
          exact hmiss (i + 1) (by omega) ha_eq
      -- Apply `Lift.lift` inside term `q` with all free digits `0` to double the zero run!
      let z := xt + 1
      let nlen := rt - Dmax - 3
      have hleft : cut q + 1 < 2 * z := by dsimp [z]; omega
      have hright : 2 * (z + nlen) + 1 < cut (q + 1) := by dsimp [z, nlen]; omega
      obtain ⟨i, hiq, o, ho_len, _, hwi⟩ := lift hleft hright (fun _ => 0) (fun _ => by decide)
      have hcut_i : cut (i + 1) ≤ cut q := mono.monotone (show i + 1 ≤ q by omega)
      rw [add] at hcut_i
      have hpow_step : 2 * (2 ^ j * (x₀ + 2 * cut K₀)) = 2 ^ (j + 1) * (x₀ + 2 * cut K₀) := by
        rw [← mul_assoc, ← pow_succ']
      have hpow10 : 2 * (10 * 2 ^ j) = 10 * 2 ^ (j + 1) := by rw [pow_succ]; ring
      refine ⟨cut i + o, 2 * nlen + 2, ?_, ?_, ?_, ?_⟩
      · dsimp [nlen, B] at *; omega
      · have hxt_le : xt ≤ xj + cut K₀ := by dsimp [xt]; omega
        omega
      · intro t ht
        rw [Nat.add_assoc, digit i (o + t) (by omega), hwi t ht]
        by_cases hev : t % 2 = 0
        · rw [if_pos hev]
        · rw [if_neg hev]
          have hd_eq := hxt_eq (1 + t / 2) (by dsimp [nlen] at ht; omega)
          rwa [show z + t / 2 = xt + (1 + t / 2) by dsimp [z]; omega]
      · intro _
        have hi_lt : i < 2 ^ (j + 1) * (x₀ + 2 * cut K₀) := by
          have hi1 : i < cut q := lt_of_lt_of_le hiq (longer_tape q)
          have hxt_le : xt ≤ xj + cut K₀ := by dsimp [xt]; omega
          omega
        exact ⟨i, hi_lt, by omega⟩
  -- Contradiction with `term_len_le_two_log10` for large `j`!
  let C := x₀ + 2 * cut K₀ + 1
  let j0 := Nat.log 2 C + 20
  obtain ⟨_, r, hr_ge, _, _, hex_term⟩ := hiter j0
  obtain ⟨i, hi_lt, hi_len⟩ := hex_term (by dsimp [j0]; omega)
  have hlen_ub : (W i).length ≤ 2 * Nat.log 10 (i + 1) + 5 :=
    term_len_le_two_log10_of_lt (p := i) (N := i + 1) (by omega)
  have hlog10_le_log2 : Nat.log 10 (i + 1) ≤ Nat.log 2 (i + 1) := by
    by_cases h0 : Nat.log 10 (i + 1) = 0
    · omega
    · apply Nat.le_log_of_pow_le (by decide : 1 < 2)
      calc 2 ^ Nat.log 10 (i + 1) ≤ 10 ^ Nat.log 10 (i + 1) := Nat.pow_le_pow_left (by decide) _
        _ ≤ i + 1 := Nat.pow_log_le_self 10 (by omega)
  have hi_le_pow : i + 1 ≤ 2 ^ (j0 + Nat.log 2 C + 2) := by
    have hC_lt : x₀ + 2 * cut K₀ < 2 ^ (Nat.log 2 C + 1) :=
      lt_of_lt_of_le (by dsimp [C]; omega) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) C).le
    have h1 : 2 ^ j0 * (x₀ + 2 * cut K₀) ≤ 2 ^ j0 * 2 ^ (Nat.log 2 C + 1) :=
      Nat.mul_le_mul_left _ hC_lt.le
    rw [← pow_add] at h1
    have h2 : 2 ^ (j0 + (Nat.log 2 C + 1)) ≤ 2 ^ (j0 + Nat.log 2 C + 2) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hlog2_ub : Nat.log 2 (i + 1) ≤ j0 + Nat.log 2 C + 2 := by
    have h1 := Nat.log_mono_right (b := 2) hi_le_pow
    rwa [Nat.log_pow (by decide : 1 < 2)] at h1
  have hpow_gt : ∀ m : ℕ, 20 ≤ m → 4 * m + 10 < 10 * 2 ^ m := by
    intro m hm; induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih => rw [pow_succ]; omega
  have hbig := hpow_gt j0 (by dsimp [j0]; omega)
  have hcmp : 2 * (j0 + Nat.log 2 C + 2) + 5 ≤ 4 * j0 + 10 := by dsimp [j0]; omega
  omega

/-- Insert a `0` after every base-10 digit of `n`: `expandZero 0 = 0`, `expandZero 1 = 10`,
`expandZero 12 = 1020`, `expandZero 123 = 102030`, etc. -/
def expandZero (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else 100 * expandZero (n / 10) + 10 * (n % 10)
termination_by n
decreasing_by omega

theorem expandZero_zero : expandZero 0 = 0 := by
  rw [expandZero]; simp

theorem expandZero_eq {n : ℕ} (hn : 1 ≤ n) :
    expandZero n = 100 * expandZero (n / 10) + 10 * (n % 10) := by
  rw [expandZero, dif_neg (by omega)]

theorem expandZero_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ expandZero n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [expandZero_eq hn]
    by_cases hq : n / 10 = 0
    · omega
    · have := ih (n / 10) (by omega) (by omega); omega

theorem digits_expandZero (n : ℕ) :
    Nat.digits 10 (expandZero n) = (Nat.digits 10 n).flatMap (fun d => [0, d]) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst hn; rw [expandZero_zero]; simp
    · have hpos : 1 ≤ n := by omega
      have hepos : 0 < expandZero n := expandZero_pos hpos
      have heq := expandZero_eq hpos
      have hdiv1 : expandZero n / 10 = 10 * expandZero (n / 10) + n % 10 := by omega
      have hmod1 : expandZero n % 10 = 0 := by omega
      have hmid_pos : 0 < 10 * expandZero (n / 10) + n % 10 := by omega
      have hdiv2 : (10 * expandZero (n / 10) + n % 10) / 10 = expandZero (n / 10) := by omega
      have hmod2 : (10 * expandZero (n / 10) + n % 10) % 10 = n % 10 := by omega
      rw [Nat.digits_def' (by decide : 1 < 10) hepos, hmod1, hdiv1,
        Nat.digits_def' (by decide : 1 < 10) hmid_pos, hmod2, hdiv2,
        ih (n / 10) (by omega)]
      conv_rhs => rw [Nat.digits_def' (by decide : 1 < 10) hpos]
      simp

private theorem flatMap_zero_reverse (l : List ℕ) :
    (l.flatMap (fun d => [0, d])).reverse = l.reverse.flatMap (fun d => [d, 0]) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp [List.flatMap_cons, ih]

private theorem flatMap_zero_len (l : List ℕ) :
    (l.flatMap (fun d => [d, 0])).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, ih]; omega

private theorem flatMap_zero_odd (l : List ℕ) (t : ℕ)
    (ht : t < (l.flatMap (fun d => [d, 0])).length) (hodd : t % 2 = 1) :
    (l.flatMap (fun d => [d, 0])).getD t 0 = 0 := by
  induction l generalizing t with
  | nil => simp at ht
  | cons a tail ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append] at ht ⊢
    cases t with
    | zero => omega
    | succ t1 =>
      cases t1 with
      | zero => rfl
      | succ t2 =>
        simp only [List.length_cons] at ht
        exact ih t2 (by omega) (by omega)

theorem word_expandZero (n : ℕ) :
    word (expandZero n) = (word n).flatMap (fun d => [d, 0]) := by
  unfold word
  rw [digits_expandZero, flatMap_zero_reverse]

/-- For every positive integer `n ≥ 1`, `expandZero n` (inserting `0` after every base-10
digit of `n`) appears unconditionally in OEIS A303462. -/
theorem expandZero_attained {n : ℕ} (hn : 1 ≤ n) : ∃ i ≥ 1, a i = expandZero n := by
  apply even_len_odd_zeros_attained (expandZero_pos hn)
  · rw [word_expandZero, flatMap_zero_len]; omega
  · intro t ht hodd
    rw [word_expandZero] at ht ⊢
    exact flatMap_zero_odd (word n) t ht hodd

theorem expandZero_pow_ten (k : ℕ) : expandZero (10 ^ k) = 10 ^ (2 * k + 1) := by
  induction k with
  | zero =>
    rw [pow_zero, expandZero_eq (by decide)]
    simp [expandZero_zero]
  | succ k ih =>
    have hpos : 1 ≤ 10 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
    rw [expandZero_eq hpos]
    have hdiv : 10 ^ (k + 1) / 10 = 10 ^ k := by rw [pow_succ]; exact Nat.mul_div_cancel _ (by decide)
    have hmod : 10 ^ (k + 1) % 10 = 0 := by rw [pow_succ]; exact Nat.mul_mod_left _ _
    rw [hdiv, hmod, ih]
    ring

/-- Every odd power of ten `10 ^ (2 * k + 1)` (`10, 1000, 100000, ...`) appears
unconditionally in OEIS A303462. -/
theorem odd_pow_ten_attained (k : ℕ) : ∃ i ≥ 1, a i = 10 ^ (2 * k + 1) := by
  rw [← expandZero_pow_ten k]
  exact expandZero_attained (Nat.one_le_pow _ _ (by decide))

/-- All nine two-digit multiples of ten (`10, 20, ..., 90`) appear unconditionally in A303462. -/
theorem ten_mul_digit_attained {d : ℕ} (hd1 : 1 ≤ d) (hd9 : d < 10) :
    ∃ i ≥ 1, a i = 10 * d := by
  have heq : expandZero d = 10 * d := by
    rw [expandZero_eq hd1, Nat.div_eq_of_lt hd9, Nat.mod_eq_of_lt hd9, expandZero_zero]
    ring
  rw [← heq]
  exact expandZero_attained hd1

theorem expandZero_strictMono : StrictMono expandZero := by
  intro x y hxy
  induction y using Nat.strong_induction_on generalizing x with
  | h y ih =>
    by_cases hx : x = 0
    · subst hx; rw [expandZero_zero]; exact expandZero_pos (by omega)
    · have hx_eq := expandZero_eq (by omega : 1 ≤ x)
      have hy_eq := expandZero_eq (by omega : 1 ≤ y)
      rw [hx_eq, hy_eq]
      by_cases hq : x / 10 < y / 10
      · have hlt := ih (y / 10) (by omega) hq
        omega
      · have hqeq : x / 10 = y / 10 := by omega
        rw [hqeq]; omega

theorem expandZero_lt_pow {k n : ℕ} (hn : n < 10 ^ k) : expandZero n < 10 ^ (2 * k) := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simp at hn; omega
    subst this; rw [expandZero_zero]; decide
  | succ k ih =>
    by_cases hn0 : n = 0
    · subst hn0; rw [expandZero_zero]; positivity
    · rw [expandZero_eq (by omega)]
      have hdiv : n / 10 < 10 ^ k := by
        rw [pow_succ] at hn; exact Nat.div_lt_of_lt_mul (by linarith)
      have hlt := ih hdiv
      have hp : 10 ^ (2 * (k + 1)) = 100 * 10 ^ (2 * k) := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
      omega

/-- Explicit square-root density lower bound from `expandZero` alone: for every `k ≥ 1`,
at least `10 ^ k - 1` explicitly constructed positive integers below `10 ^ (2 * k)` appear
in OEIS A303462. -/
theorem explicit_sqrt_attained_card (k : ℕ) :
    10 ^ k - 1 ≤ ((Finset.Ico 1 (10 ^ (2 * k))).filter fun m => ∃ i ≥ 1, a i = m).card := by
  let S := Finset.Ico 1 (10 ^ k)
  have hcard : S.card = 10 ^ k - 1 := by simp [S]
  rw [← hcard]
  have hsub : S.image expandZero ⊆ (Finset.Ico 1 (10 ^ (2 * k))).filter fun m => ∃ i ≥ 1, a i = m := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
    have hn1 := (Finset.mem_Ico.mp hn).1
    have hn2 := (Finset.mem_Ico.mp hn).2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨expandZero_pos hn1, expandZero_lt_pow hn2⟩, expandZero_attained hn1⟩
  have hinj : (S.image expandZero).card = S.card :=
    Finset.card_image_of_injective S expandZero_strictMono.injective
  have := Finset.card_le_card hsub
  omega

/-- Purely conceptual two-digit symmetry theorem (combining `Repunits.either_even_or_odd_const_attained`):
for any two nonzero decimal digits `d₁, d₂ ∈ {1..9}`, at least one of `10 * d₁ + d₂` and
`10 * d₂ + d₁` appears unconditionally in OEIS A303462. -/
theorem two_digit_pair_attained {d₁ d₂ : ℕ} (h1a : 1 ≤ d₁) (h1b : d₁ < 10)
    (h2a : 1 ≤ d₂) (h2b : d₂ < 10) :
    (∃ i ≥ 1, a i = 10 * d₁ + d₂) ∨ (∃ i ≥ 1, a i = 10 * d₂ + d₁) := by
  have hword : ∀ x y : ℕ, 1 ≤ x → x < 10 → 1 ≤ y → y < 10 → word (10 * x + y) = [x, y] := by
    intro x y hx1 hx9 hy1 hy9
    unfold word
    have hpos : 0 < 10 * x + y := by omega
    rw [Nat.digits_def' (by decide : 1 < 10) hpos,
      show (10 * x + y) % 10 = y by omega,
      show (10 * x + y) / 10 = x by omega,
      Nat.digits_of_lt 10 x (by omega) hx9]
    rfl
  rcases either_even_or_odd_const_attained h1a h1b with hE | hO
  · left
    apply hE (10 * d₁ + d₂) (by omega)
    intro t ht hev
    rw [hword d₁ d₂ h1a h1b h2a h2b] at ht ⊢
    have ht0 : t = 0 := by simp at ht; omega
    subst ht0; rfl
  · right
    apply hO (10 * d₂ + d₁) (by omega)
    intro t ht hodd
    rw [hword d₂ d₁ h2a h2b h1a h1b] at ht ⊢
    have ht1 : t = 1 := by simp at ht; omega
    subst ht1; rfl

end
end Suffix303
#print axioms Suffix303.even_len_odd_zeros_attained
#print axioms Suffix303.expandZero_attained
#print axioms Suffix303.odd_pow_ten_attained
#print axioms Suffix303.ten_mul_digit_attained
#print axioms Suffix303.explicit_sqrt_attained_card
#print axioms Suffix303.two_digit_pair_attained
