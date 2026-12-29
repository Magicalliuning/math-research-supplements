import ZeroSparse
/-!
# Free-Digit Decrement and Parity-Lock Descent on Ordered Affine Orbits (R1.H2.R3.H2)

Studies infinite ordered affine branches `a (k n + 1) = (affineStep b)^[n] u`
(matching `OMA.R_oeis_a303462_R1_H2_R3.H2`, where `affineStep b x = 10^(word b).length * x + b`
appends the decimal word of `b` to `x`):

* `term_len_lt_cut`: for every `p ≥ 10`, `(W p).length < cut p` (using `SharpLength`).
  Consequently, no term at `p ≥ 10` ever self-references its own digits in `Fits` or `next`.
* `free_digit_decrement_descent`: whenever `k ≥ 10` and `cut k` places a non-minimal
  digit of `u` (leading digit `≥ 2`, or any later digit `≥ 1`) at an odd (free) absolute
  position, decrementing that single digit yields `y < u` of the same length whose `n`-th
  affine iterate `(affineStep b)^[n] y` fits `stream k` and is `< a (k + 1)`, hence already
  appeared at some `i < k`.
* `rich_u_affine_descent`: if `u` has both a non-minimal even-indexed digit and a nonzero
  odd-indexed digit (`1 - O(10^{-d/2})` of all `d`-digit integers), then `R3.H2` holds
  unconditionally already at `n = 10`, regardless of `b` or `k`.
* `non_pow_ten_parity_locked`: for any `u` that is not a power of `10`, any branch
  failing `R3.H2` must have constant start parity `cut (k n) % 2` for all `n ≥ 10`.
* `repunit_or_expandZero_b_affine_descent`: combining `Repunits.repunit_attained` and
  `ZeroSparse.expandZero_attained`, any ordered affine branch whose step `b` is a decimal
  repunit or a zero-expanded integer (`expandZero m`) satisfies `R3.H2` at `n = 1, y = 0`.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

/-- Affine append map `x ↦ 10^|word b| * x + b`, matching `R_oeis_a303462_R1_H2_R3`. -/
def affineStep (b x : ℕ) : ℕ := 10 ^ (word b).length * x + b

theorem affineStep_eq_digits (b x : ℕ) :
    affineStep b x = 10 ^ (Nat.digits 10 b).length * x + b := by
  unfold affineStep word; rw [List.length_reverse]

theorem affineStep_strictMono (b : ℕ) : StrictMono (affineStep b) := by
  intro x y hxy
  unfold affineStep
  have hp : 0 < 10 ^ (word b).length := by positivity
  have := Nat.mul_lt_mul_of_pos_left hxy hp
  omega

theorem word_append_pow (x z : ℕ) :
    word (10 ^ (word z).length * x + z) = word x ++ word z := by
  unfold word
  rw [List.length_reverse, Nat.add_comm, ← Nat.digits_append_digits (by decide : 0 < 10),
    List.reverse_append]

theorem affineStep_iter_pos {u b : ℕ} (hu : 1 ≤ u) (hb : 1 ≤ b) (n : ℕ) :
    1 ≤ (affineStep b)^[n] u := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    unfold affineStep
    omega

theorem affineStep_iter_word {u b : ℕ} (n : ℕ) :
    word ((affineStep b)^[n] u) = word u ++ (List.replicate n (word b)).flatten := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change word (10 ^ (word b).length * ((affineStep b)^[n] u) + b) = _
    rw [word_append_pow, ih, List.replicate_succ', List.flatten_append, List.flatten_singleton,
      List.append_assoc]

/-- For every `p ≥ 10`, the digit length `(W p).length` is strictly smaller than `cut p`,
so term `p` never self-references its own digits in `Fits` or `Erasure.next`. -/
theorem term_len_lt_cut {p : ℕ} (hp : 10 ≤ p) : (W p).length < cut p := by
  have hlen : (W p).length ≤ 2 * Nat.log 10 (p + 1) + 5 :=
    term_len_le_two_log10_of_lt (p := p) (N := p + 1) (by omega)
  have hcut : p ≤ cut p := longer_tape p
  have hlog : 2 * Nat.log 10 (p + 1) + 5 < p := by
    by_cases hL : Nat.log 10 (p + 1) ≤ 1
    · omega
    · have hpow_lt : ∀ L : ℕ, 2 ≤ L → 2 * L + 6 < 10 ^ L := by
        intro L hL2; induction L, hL2 using Nat.le_induction with
        | base => norm_num
        | succ L _ ih => rw [pow_succ]; omega
      have h1 := hpow_lt (Nat.log 10 (p + 1)) (by omega)
      have h2 : 10 ^ Nat.log 10 (p + 1) ≤ p + 1 := Nat.pow_log_le_self 10 (by omega)
      omega
  omega

private theorem ofDigits_set_sub_one (l : List ℕ) (k : ℕ) (hk : k < l.length)
    (hpos : 1 ≤ l[k]) :
    Nat.ofDigits 10 (l.set k (l[k] - 1)) < Nat.ofDigits 10 l := by
  induction l generalizing k with
  | nil => simp at hk
  | cons d t ih =>
    cases k with
    | zero =>
      simp only [List.set_cons_zero, List.getElem_cons_zero, Nat.ofDigits_cons] at hpos ⊢
      omega
    | succ k' =>
      simp only [List.set_cons_succ, List.getElem_cons_succ, Nat.ofDigits_cons] at hpos ⊢
      have hk' : k' < t.length := by simp at hk; omega
      have hlt := ih k' hk' hpos
      omega

private theorem reverse_set_eq {α : Type*} (l : List α) (j : ℕ) (hj : j < l.length) (x : α) :
    (l.set j x).reverse = l.reverse.set (l.length - 1 - j) x := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_reverse, List.length_set, List.getElem_set]
    by_cases h : j = l.length - 1 - i
    · have h2 : l.length - 1 - j = i := by simp at hi1; omega
      rw [if_pos h, if_pos h2]
    · have h2 : l.length - 1 - j ≠ i := by simp at hi1; omega
      rw [if_neg h, if_neg h2]

/-- Decrementing a single non-minimal digit of `word u` produces `y < u` of the same
decimal length whose word agrees with `word u` at every other position. -/
theorem dec_digit_exists {u j : ℕ} (hu : 1 ≤ u) (hj : j < (word u).length)
    (hdec : (j = 0 ∧ 2 ≤ (word u).getD 0 0) ∨ (1 ≤ j ∧ 1 ≤ (word u).getD j 0)) :
    ∃ y < u, 1 ≤ y ∧ (word y).length = (word u).length ∧
      ∀ t < (word u).length, t ≠ j → (word y).getD t 0 = (word u).getD t 0 := by
  let w := (word u).set j ((word u).getD j 0 - 1)
  have hw_len : w.length = (word u).length := List.length_set
  have hw_pos : 0 < w.length := by rw [hw_len]; exact headsize hu
  have hwu_lt : ∀ x ∈ word u, x < 10 := fun x hx => by
    unfold word at hx
    exact Nat.digits_lt_base (by decide : 1 < 10) (List.mem_reverse.mp hx)
  have hw_lt : ∀ x ∈ w, x < 10 := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    dsimp [w] at hi ⊢
    rw [List.getElem_set]
    split
    · have hd_lt : (word u).getD j 0 < 10 := by
        rw [List.getD_eq_getElem _ _ hj]; exact hwu_lt _ (List.getElem_mem hj)
      omega
    · exact hwu_lt _ (List.getElem_mem (by simp at hi; exact hi))
  have hw_head_pos : 0 < w[0]'hw_pos := by
    dsimp [w]
    rw [List.getElem_set]
    by_cases hj0 : j = 0
    · rw [if_pos hj0, hj0]
      rcases hdec with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
    · rw [if_neg hj0]
      have := lead hu
      rw [List.getD_eq_getElem _ _ (headsize hu)] at this
      omega
  cases hw_cons : w with
  | nil => simp [hw_cons] at hw_pos
  | cons d0 tail =>
    have hd0_pos : d0 ≠ 0 := by
      have : w[0]'hw_pos = d0 := by simp [hw_cons]
      omega
    obtain ⟨y, hy_pos, hy_word⟩ := encode hd0_pos (fun x hx => hw_lt x (hw_cons ▸ hx))
    have hyw : word y = w := by rw [hy_word, hw_cons]
    have hy_lt : y < u := by
      have hdy : Nat.digits 10 y = (word y).reverse := by unfold word; simp
      have hdu : Nat.digits 10 u = (word u).reverse := by unfold word; simp
      have hrev := reverse_set_eq (word u) j hj ((word u).getD j 0 - 1)
      have hidx : (word u).length - 1 - j < (Nat.digits 10 u).length := by
        rw [hdu, List.length_reverse]; omega
      have hget_eq : (Nat.digits 10 u)[(word u).length - 1 - j]'hidx = (word u).getD j 0 := by
        rw [List.getD_eq_getElem _ _ hj]
        simp only [hdu, List.getElem_reverse]
        congr 1; omega
      have hpos_k : 1 ≤ (Nat.digits 10 u)[(word u).length - 1 - j]'hidx := by
        rw [hget_eq]
        rcases hdec with ⟨hj0, h2⟩ | ⟨_, h1⟩
        · rw [hj0]; omega
        · omega
      have hdigits_eq : Nat.digits 10 y =
          (Nat.digits 10 u).set ((word u).length - 1 - j)
            ((Nat.digits 10 u)[(word u).length - 1 - j]'hidx - 1) := by
        rw [hdy, hyw, hrev, ← hdu, hget_eq]
      rw [← Nat.ofDigits_digits 10 y, ← Nat.ofDigits_digits 10 u, hdigits_eq]
      exact ofDigits_set_sub_one (Nat.digits 10 u) ((word u).length - 1 - j) hidx hpos_k
    refine ⟨y, hy_lt, hy_pos, by rw [hyw, hw_len], ?_⟩
    intro t ht hne
    rw [hyw, List.getD_eq_getElem _ _ (by rw [hw_len]; exact ht),
      List.getD_eq_getElem _ _ ht]
    dsimp [w]
    rw [List.getElem_set_ne (Ne.symm hne)]

/-- Core free-digit decrement theorem on ordered affine orbits: if `k ≥ 10` and `cut k`
places some non-minimal digit `j` of `u` at an odd (free) absolute tape position
`(cut k + j) % 2 = 1`, then `(affineStep b)^[n] y` already appeared at some `i < k`
for a strictly smaller `y < u`. -/
theorem free_digit_decrement_descent {u b : ℕ} (hu : 1 ≤ u) (hb : 1 ≤ b)
    {k n j : ℕ} (hk : 10 ≤ k) (ha : a (k + 1) = (affineStep b)^[n] u)
    (hj : j < (word u).length)
    (hfree : (cut k + j) % 2 = 1)
    (hdec : (j = 0 ∧ 2 ≤ (word u).getD 0 0) ∨ (1 ≤ j ∧ 1 ≤ (word u).getD j 0)) :
    ∃ y < u, ∃ i < k, a (i + 1) = (affineStep b)^[n] y := by
  obtain ⟨y, hy_lt, hy_pos, hy_len, hy_eq⟩ := dec_digit_exists hu hj hdec
  let m := (affineStep b)^[n] y
  let m₀ := (affineStep b)^[n] u
  have hm_pos : 1 ≤ m := affineStep_iter_pos hy_pos hb n
  have hm_lt : m < a (k + 1) := by
    rw [ha]
    exact (affineStep_strictMono b).iterate n hy_lt
  have hwm : word m = word y ++ (List.replicate n (word b)).flatten := affineStep_iter_word n
  have hwm0 : word m₀ = word u ++ (List.replicate n (word b)).flatten := affineStep_iter_word n
  have hW_eq : W k = word m₀ := by unfold W; rw [ha]
  have hlen_eq : (word m).length = (W k).length := by
    rw [hW_eq, hwm, hwm0, List.length_append, List.length_append, hy_len]
  have hroom : (W k).length < cut k := term_len_lt_cut hk
  have hget_eq : ∀ t < (word m).length, t ≠ j → (word m).getD t 0 = (W k).getD t 0 := by
    intro t ht hne
    rw [hW_eq, hwm, hwm0]
    by_cases htu : t < (word u).length
    · rw [List.getD_append _ _ _ t (by rw [hy_len]; exact htu),
        List.getD_append _ _ _ t htu]
      exact hy_eq t htu hne
    · rw [List.getD_append_right _ _ _ t (by rw [hy_len]; omega),
        List.getD_append_right _ _ _ t (by omega), hy_len]
  have ha_step : sInf {x | Extendable (terms k ++ [x])} = a (k + 1) := by
    have eq := terms_getD_eq_a (n := k + 1) (N := k + 1) (by omega) le_rfl
    rw [Nat.add_sub_cancel] at eq
    change (terms k ++ [sInf {x | Extendable (terms k ++ [x])}]).getD k 0 = a (k + 1) at eq
    rw [List.getD_append_right _ _ _ _ (by rw [terms_length]), terms_length, Nat.sub_self] at eq
    exact eq
  have hstream_step : stream (k + 1) = stream k ++ W k := by
    simp only [stream, W, terms, tape, List.map_append, List.map_singleton,
      List.flatten_append, List.flatten_singleton, word, ha_step]
  have hfits : Fits (stream k) m := by
    constructor
    · intro r hr
      rw [List.length_append] at hr
      change 2 * r < cut k + (word m).length at hr
      have hrm : r < cut k := by omega
      have hW_fits : (stream (k + 1)).getD (2 * r) 0 = (stream (k + 1)).getD r 0 :=
        (good (k + 1)).1.2.2 r (by change 2 * r < cut (k + 1); rw [add, ← hlen_eq]; exact hr)
      rw [hstream_step, List.getD_append _ _ _ r hrm] at hW_fits
      rw [List.getD_append _ _ _ r hrm]
      by_cases h2r : 2 * r < cut k
      · rw [List.getD_append _ _ _ _ h2r]
        rwa [List.getD_append _ _ _ _ h2r] at hW_fits
      · rw [List.getD_append_right _ _ _ _ (by change cut k ≤ 2 * r; omega)]
        rw [List.getD_append_right _ _ _ _ (by change cut k ≤ 2 * r; omega)] at hW_fits
        change (word m).getD (2 * r - cut k) 0 = (stream k).getD r 0
        change (W k).getD (2 * r - cut k) 0 = (stream k).getD r 0 at hW_fits
        rw [hget_eq (2 * r - cut k) (by omega) (by omega)]
        exact hW_fits
    · rw [Erasure.next]
      by_cases hne : 0 < (stream k ++ word m).length ∧ (stream k ++ word m).length % 2 = 0
      · rw [if_pos hne]
        rw [List.length_append] at hne ⊢
        change 0 < cut k + (word m).length ∧ (cut k + (word m).length) % 2 = 0 at hne
        change (stream k ++ word m).getD ((cut k + (word m).length) / 2) 0 ≠ 0
        have hlt : (cut k + (word m).length) / 2 < cut k := by omega
        rw [List.getD_append _ _ _ _ hlt]
        have hnext : Erasure.next (stream (k + 1)) ≠ 0 := (good (k + 1)).2
        rw [Erasure.next] at hnext
        have hne' : 0 < (stream (k + 1)).length ∧ (stream (k + 1)).length % 2 = 0 := by
          change 0 < cut (k + 1) ∧ cut (k + 1) % 2 = 0
          rw [add, ← hlen_eq]; exact hne
        rw [if_pos hne'] at hnext
        have hlen_s : (stream (k + 1)).length = cut k + (word m).length := by
          change cut (k + 1) = _; rw [add, hlen_eq]
        rw [hlen_s, hstream_step, List.getD_append _ _ _ _ hlt] at hnext
        exact hnext
      · rw [if_neg hne]; decide
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (earlier hm_pos hfits hm_lt)
  have hi_lt : i < k := by rwa [terms_length] at hi
  have ha_eq : a (i + 1) = m := by
    have eq := terms_getD_eq_a (n := i + 1) (N := k) (by omega) (by omega)
    rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi, he] at eq
    exact eq.symm
  exact ⟨y, hy_lt, i, hi_lt, ha_eq⟩

/-- Predicate: `word u` has a non-minimal even-indexed digit (`u_0 ≥ 2` or some `u_{2j} ≥ 1`
with `j ≥ 1`). -/
def HasNonMinEvenDigit (u : ℕ) : Prop :=
  2 ≤ (word u).getD 0 0 ∨ ∃ j : ℕ, 1 ≤ j ∧ 2 * j < (word u).length ∧ 1 ≤ (word u).getD (2 * j) 0

/-- Predicate: `word u` has a nonzero odd-indexed digit (`u_{2j+1} ≥ 1`). -/
def HasNonZeroOddDigit (u : ℕ) : Prop :=
  ∃ j : ℕ, 2 * j + 1 < (word u).length ∧ 1 ≤ (word u).getD (2 * j + 1) 0

/-- Every positive integer `u` that is not a power of `10` has either a non-minimal
even-indexed digit or a nonzero odd-indexed digit. -/
theorem non_pow_ten_has_nonmin_digit {u : ℕ} (hu : 1 ≤ u) (hnot : ∀ t : ℕ, u ≠ 10 ^ t) :
    HasNonMinEvenDigit u ∨ HasNonZeroOddDigit u := by
  by_contra hnone
  push Not at hnone
  unfold HasNonMinEvenDigit HasNonZeroOddDigit at hnone
  push Not at hnone
  rcases hnone with ⟨⟨h0_lt, heven0⟩, hodd0⟩
  have h0_pos : 0 < (word u).getD 0 0 := Nat.pos_of_ne_zero (lead hu)
  have h0_eq : (word u).getD 0 0 = 1 := by omega
  have hall0 : ∀ t, 1 ≤ t → t < (word u).length → (word u).getD t 0 = 0 := by
    intro t ht1 htlen
    by_cases hp : t % 2 = 0
    · have := heven0 (t / 2) (by omega) (by omega)
      rw [show 2 * (t / 2) = t by omega] at this; omega
    · have := hodd0 (t / 2) (by omega)
      rw [show 2 * (t / 2) + 1 = t by omega] at this; omega
  have hword_eq : word u = 1 :: List.replicate ((word u).length - 1) 0 := by
    apply List.ext_getElem
    · simp; have := headsize hu; omega
    · intro i hi1 hi2
      have hget : (word u)[i]'hi1 = (word u).getD i 0 := (List.getD_eq_getElem _ 0 hi1).symm
      rw [hget]
      cases i with
      | zero => simpa using h0_eq
      | succ i' =>
        simp only [List.getElem_cons_succ, List.getElem_replicate]
        exact hall0 (i' + 1) (by omega) hi1
  have hdigits : Nat.digits 10 u = List.replicate ((word u).length - 1) 0 ++ [1] := by
    have hdu : Nat.digits 10 u = (word u).reverse := by unfold word; simp
    conv_lhs => rw [hdu, hword_eq]
    rw [List.reverse_cons, List.reverse_replicate]
  have hof : ∀ m : ℕ, Nat.ofDigits 10 (List.replicate m 0 ++ [1]) = 10 ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [List.replicate_succ, List.cons_append, Nat.ofDigits_cons, ih, zero_add, pow_succ']
  have hu_eq : u = 10 ^ ((word u).length - 1) := by
    conv_lhs => rw [← Nat.ofDigits_digits 10 u, hdigits, hof]
  exact hnot ((word u).length - 1) hu_eq

/-- Unconditional `R1.H2.R3.H2` descent for every rich `u` (having both a non-minimal
even-indexed digit and a nonzero odd-indexed digit), already at `n = 10`. -/
theorem rich_u_affine_descent {u b : ℕ} (hu : 1 ≤ u) (hb : 1 ≤ b)
    (heven : HasNonMinEvenDigit u) (hodd : HasNonZeroOddDigit u)
    {k : ℕ → ℕ} (hk : StrictMono k) (ha : ∀ n, a (k n + 1) = (affineStep b)^[n] u) :
    ∃ n : ℕ, 0 < n ∧ ∃ y < u, ∃ i : ℕ, a (i + 1) = (affineStep b)^[n] y := by
  have hk10 : 10 ≤ k 10 := hk.id_le 10
  by_cases hpar : cut (k 10) % 2 = 0
  · obtain ⟨j, hjlt, hjpos⟩ := hodd
    obtain ⟨y, hy_lt, i, _, hi⟩ := free_digit_decrement_descent hu hb hk10 (ha 10) hjlt
      (by omega) (.inr ⟨by omega, hjpos⟩)
    exact ⟨10, by decide, y, hy_lt, i, hi⟩
  · rcases heven with h0 | ⟨j, hj1, hjlt, hjpos⟩
    · obtain ⟨y, hy_lt, i, _, hi⟩ := free_digit_decrement_descent hu hb hk10 (ha 10) (headsize hu)
        (by omega) (.inl ⟨rfl, h0⟩)
      exact ⟨10, by decide, y, hy_lt, i, hi⟩
    · obtain ⟨y, hy_lt, i, _, hi⟩ := free_digit_decrement_descent hu hb hk10 (ha 10) hjlt
        (by omega) (.inr ⟨by omega, hjpos⟩)
      exact ⟨10, by decide, y, hy_lt, i, hi⟩

/-- Parity-lock theorem for `R1.H2.R3.H2`: if `u` is not a power of `10` and an infinite
ordered affine branch `a (k n + 1) = (affineStep b)^[n] u` fails `R3.H2`, then `cut (k n)`
must have constant parity for all `n ≥ 10`. -/
theorem non_pow_ten_parity_locked {u b : ℕ} (hu : 1 ≤ u) (hb : 1 ≤ b)
    (hnot : ∀ t : ℕ, u ≠ 10 ^ t)
    {k : ℕ → ℕ} (hk : StrictMono k) (ha : ∀ n, a (k n + 1) = (affineStep b)^[n] u)
    (hfail : ∀ n > 0, ∀ y < u, ∀ i, a (i + 1) ≠ (affineStep b)^[n] y) :
    ∀ n ≥ 10, cut (k n) % 2 = cut (k 10) % 2 := by
  have hdisj := non_pow_ten_has_nonmin_digit hu hnot
  have hno_odd : HasNonMinEvenDigit u → ∀ n ≥ 10, cut (k n) % 2 = 0 := by
    intro hev n hn
    by_contra hodd_par
    have hkn : 10 ≤ k n := le_trans hn (hk.id_le n)
    rcases hev with h0 | ⟨j, hj1, hjlt, hjpos⟩
    · obtain ⟨y, hy, i, _, hi⟩ := free_digit_decrement_descent hu hb hkn (ha n) (headsize hu)
        (by omega) (.inl ⟨rfl, h0⟩)
      exact hfail n (by omega) y hy i hi
    · obtain ⟨y, hy, i, _, hi⟩ := free_digit_decrement_descent hu hb hkn (ha n) hjlt
        (by omega) (.inr ⟨by omega, hjpos⟩)
      exact hfail n (by omega) y hy i hi
  have hno_even : HasNonZeroOddDigit u → ∀ n ≥ 10, cut (k n) % 2 = 1 := by
    intro hodd n hn
    by_contra hev_par
    have hkn : 10 ≤ k n := le_trans hn (hk.id_le n)
    obtain ⟨j, hjlt, hjpos⟩ := hodd
    obtain ⟨y, hy, i, _, hi⟩ := free_digit_decrement_descent hu hb hkn (ha n) hjlt
      (by omega) (.inr ⟨by omega, hjpos⟩)
    exact hfail n (by omega) y hy i hi
  rcases hdisj with hev | hodd
  · intro n hn; rw [hno_odd hev n hn, hno_odd hev 10 le_rfl]
  · intro n hn; rw [hno_even hodd n hn, hno_even hodd 10 le_rfl]

/-- Unconditional `R1.H2.R3.H2` descent (with `n = 1, y = 0`) whenever the step `b` is
either a decimal repunit or a zero-expanded integer `expandZero m`. -/
theorem repunit_or_expandZero_b_affine_descent {u b : ℕ} (hu : 1 ≤ u)
    (hb : (∃ c d : ℕ, 1 ≤ c ∧ c < 10 ∧ 1 ≤ d ∧ b = c * (10 ^ d - 1) / 9) ∨
          (∃ m : ℕ, 1 ≤ m ∧ b = expandZero m)) :
    ∃ n : ℕ, 0 < n ∧ ∃ y < u, ∃ i : ℕ, a (i + 1) = (affineStep b)^[n] y := by
  have hb_att : ∃ i ≥ 1, a i = b := by
    rcases hb with ⟨c, d, hc1, hc9, hd, rfl⟩ | ⟨m, hm, rfl⟩
    · exact repunit_attained hc1 hc9 hd
    · exact expandZero_attained hm
  obtain ⟨i, hi, hai⟩ := hb_att
  refine ⟨1, by decide, 0, hu, i - 1, ?_⟩
  rw [Nat.sub_add_cancel hi, hai, Function.iterate_one]
  unfold affineStep; simp

end
end Suffix303
#print axioms Suffix303.term_len_lt_cut
#print axioms Suffix303.dec_digit_exists
#print axioms Suffix303.free_digit_decrement_descent
#print axioms Suffix303.non_pow_ten_has_nonmin_digit
#print axioms Suffix303.rich_u_affine_descent
#print axioms Suffix303.non_pow_ten_parity_locked
#print axioms Suffix303.repunit_or_expandZero_b_affine_descent
