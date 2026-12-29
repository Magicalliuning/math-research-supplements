import AffineParity
/-!
# Arrival-Record Parity Law, Scale-`s` Residue-Record Minimality, and Stuck-Tree Parity Locking

Uses `AffineParity.term_len_lt_cut` (`p ≥ 10 → (W p).length < cut p`, ruling out self-reference)
to prove sharp unconditional parity and prefix-minimality laws for arrival records (`Arrival.Record`),
generalized scale-`s` residue records, and permanent stuck trees on the true greedy orbit of
OEIS A303462:

* `scale_record_free_digit_min`: for every `k ≥ 10` and `1 ≤ s < (W k).length`, if `a (k + 1)`
  has nonzero remainder modulo `10^s` and no earlier smaller term shares its residue modulo `10^s`,
  then every free digit (at absolute odd position) strictly before the last `s` digits of `W k`
  must be minimal (`1` at index `0`, `0` at every later free index).
* `odd_cut_arrival_record_lead_one`: for every `k ≥ 10`, every arrival record occurring at
  odd start parity `cut k % 2 = 1` MUST have leading digit `1` (`a (k + 1) < 2 * 10^(|W k| - 1)`).
* `lead_ge_two_arrival_record_even_cut`: for every `k ≥ 10`, every arrival record with leading
  digit `≥ 2` MUST occur at even start parity `cut k % 2 = 0`, with `D (headAt k)` equal to its
  leading digit.
* `rich_prefix_never_scale_record`: if `W k` (`k ≥ 10`) has a non-minimal even-indexed digit and
  a non-minimal odd-indexed digit strictly before its last `s` digits, it can never be a
  scale-`s` residue record.
* `stuck_lead_ge_two_even_cut` & `stuck_extension_tree_even_cut`: every permanently stuck integer
  with leading digit `≥ 2` (and every stuck decimal extension `10^t * x + w`, `w < 10^t`)
  occurring at index `k ≥ 10` is parity-locked to `cut k % 2 = 0` with `D (headAt k) = lead x`.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

/-- Term `k` (value `a (k + 1)`) is a scale-`s` residue record if `1 ≤ s < |W k|`,
`a (k + 1) % 10^s > 0`, and no earlier term `a (j + 1) < a (k + 1)` (`j < k`) has the
same residue modulo `10^s`. -/
def ScaleRecord (k s : ℕ) : Prop :=
  1 ≤ s ∧ s < (W k).length ∧ 0 < a (k + 1) % 10 ^ s ∧
    ∀ j < k, a (j + 1) < a (k + 1) → a (j + 1) % 10 ^ s ≠ a (k + 1) % 10 ^ s

/-- Standard arrival record (matching `Arrival.Record`): `s = |W k| - 1`. -/
def ArrivalRecord (k : ℕ) : Prop :=
  ∃ d : ℕ, 10 ^ d ≤ a (k + 1) ∧ a (k + 1) < 10 ^ (d + 1) ∧ 0 < a (k + 1) % 10 ^ d ∧
    ∀ j < k, a (j + 1) < a (k + 1) → a (j + 1) % 10 ^ d ≠ a (k + 1) % 10 ^ d

/-- Permanently stuck positive integer (matching `Stuck` in `Average`/`Arrival`). -/
def StuckVal (x : ℕ) : Prop :=
  ∃ d : ℕ, 10 ^ d ≤ x ∧ x < 10 ^ (d + 1) ∧ 0 < x % 10 ^ d ∧
    ∀ y < x, y % 10 ^ d = x % 10 ^ d → ∀ j : ℕ, a (j + 1) ≠ y

private theorem ofDigits_set_sub_one_eq (l : List ℕ) (p : ℕ) (hp : p < l.length)
    (hpos : 1 ≤ l[p]) :
    Nat.ofDigits 10 (l.set p (l[p] - 1)) + 10 ^ p = Nat.ofDigits 10 l := by
  induction l generalizing p with
  | nil => simp at hp
  | cons d t ih =>
    cases p with
    | zero =>
      simp only [List.set_cons_zero, List.getElem_cons_zero, Nat.ofDigits_cons, pow_zero] at hpos ⊢
      omega
    | succ p' =>
      simp only [List.set_cons_succ, List.getElem_cons_succ, Nat.ofDigits_cons] at hpos ⊢
      have hp' : p' < t.length := by simp at hp; omega
      have hih := ih p' hp' hpos
      rw [pow_succ']
      omega

private theorem reverse_set_eq' {α : Type*} (l : List α) (j : ℕ) (hj : j < l.length) (x : α) :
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

private theorem digits_getElem_eq (t : ℕ) :
    ∀ x : ℕ, (ht : t < (Nat.digits 10 x).length) → (Nat.digits 10 x)[t] = (x / 10 ^ t) % 10 := by
  induction t with
  | zero =>
    intro x ht
    have hx : x ≠ 0 := by intro h; subst h; simp at ht
    simp [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero hx)]
  | succ t ih =>
    intro x ht
    have hx : x ≠ 0 := by intro h; subst h; simp at ht
    have hdef := Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero hx)
    have ht' : t < (Nat.digits 10 (x / 10)).length := by
      rw [hdef, List.length_cons] at ht; omega
    have hstep : (Nat.digits 10 x)[t + 1]'ht = (Nat.digits 10 (x / 10))[t]'ht' := by
      simp only [hdef, List.getElem_cons_succ]
    rw [hstep, ih (x / 10) ht', Nat.div_div_eq_div_mul, ← pow_succ']

private theorem word_length_eq_succ_iff {x d : ℕ} (hx : 1 ≤ x) :
    (word x).length = d + 1 ↔ 10 ^ d ≤ x ∧ x < 10 ^ (d + 1) := by
  have hlen : (word x).length = (Nat.digits 10 x).length := by unfold word; rw [List.length_reverse]
  rw [hlen]
  constructor
  · intro h
    constructor
    · have hlog := Nat.length_digits 10 x (by decide) (by omega)
      have hlg : Nat.log 10 x = d := by omega
      rw [← hlg]; exact Nat.pow_log_le_self 10 (by omega)
    · rw [← h]; exact Nat.lt_base_pow_length_digits (by decide : 1 < 10)
  · rintro ⟨hlo, hhi⟩
    have hlog := Nat.length_digits 10 x (by decide) (by omega)
    have h1 : d ≤ Nat.log 10 x := Nat.le_log_of_pow_le (by decide) hlo
    have h2 : Nat.log 10 x < d + 1 := Nat.log_lt_of_lt_pow (by omega) hhi
    omega

theorem arrivalRecord_iff_scaleRecord {k : ℕ} :
    ArrivalRecord k ↔ 2 ≤ (W k).length ∧ ScaleRecord k ((W k).length - 1) := by
  have hpos : 1 ≤ a (k + 1) := (step k).1.1
  constructor
  · rintro ⟨d, hlo, hhi, hnz, hno⟩
    have hwl : (W k).length = d + 1 := (word_length_eq_succ_iff hpos).mpr ⟨hlo, hhi⟩
    have hd1 : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      subst hd0; rw [pow_zero, Nat.mod_one] at hnz; omega
    refine ⟨by omega, by omega, by omega, ?_, ?_⟩
    · rwa [hwl, Nat.add_sub_cancel]
    · rw [hwl, Nat.add_sub_cancel]; exact hno
  · rintro ⟨hlen2, _, _, hnz, hno⟩
    have hwl : (word (a (k + 1))).length = ((W k).length - 1) + 1 := by
      change (W k).length = ((W k).length - 1) + 1; omega
    have hbd := (word_length_eq_succ_iff (d := (W k).length - 1) hpos).mp hwl
    exact ⟨(W k).length - 1, hbd.1, hbd.2, hnz, hno⟩

/-- Helper: decrementing digit `j` of `W k` (when `j` is free, `k ≥ 10`, and the digit at `j`
is `≥ 2` if `j = 0`, or `≥ 1` if `j > 0`) produces a strictly smaller integer `y` that fits
`stream k` and satisfies `y + 10 ^ ((W k).length - 1 - j) = a (k + 1)`. -/
private theorem free_digit_decrement_exact {k j : ℕ} (hk : 10 ≤ k) (hj : j < (W k).length)
    (hfree : (cut k + j) % 2 = 1)
    (hdec : (j = 0 ∧ 2 ≤ (W k).getD 0 0) ∨ (0 < j ∧ 1 ≤ (W k).getD j 0)) :
    ∃ i < k, a (i + 1) + 10 ^ ((W k).length - 1 - j) = a (k + 1) := by
  have hlen_lt_cut : (W k).length < cut k := term_len_lt_cut hk
  let newW : List ℕ := (W k).set j ((W k).getD j 0 - 1)
  have hnew_len : newW.length = (W k).length := List.length_set
  have hnew_get : ∀ t < (W k).length, newW.getD t 0 =
      if t = j then (W k).getD j 0 - 1 else (W k).getD t 0 := by
    intro t ht
    rw [List.getD_eq_getElem _ _ (by rw [hnew_len]; exact ht),
      List.getElem_set]
    by_cases htj : j = t
    · rw [if_pos htj, if_pos htj.symm]
    · rw [if_neg htj, if_neg (Ne.symm htj), List.getD_eq_getElem _ _ ht]
  have hne : newW ≠ [] := by
    intro h; have hl : newW.length = 0 := by rw [h]; rfl
    omega
  obtain ⟨d0, rest, hcons⟩ := List.exists_cons_of_ne_nil hne
  have hd0_eq : d0 = newW.getD 0 0 := by simp [hcons]
  have hd0_ne : d0 ≠ 0 := by
    rw [hd0_eq, hnew_get 0 (by omega)]
    by_cases hj0 : 0 = j
    · subst hj0
      rw [if_pos rfl]
      rcases hdec with ⟨_, h2⟩ | ⟨hgt, _⟩
      · omega
      · omega
    · rw [if_neg hj0]
      exact lead (step k).1.1
  have hbound : ∀ x ∈ d0 :: rest, x < 10 := by
    intro x hx; rw [← hcons] at hx
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
    have htl : t < (W k).length := by rwa [hnew_len] at ht
    have hget : newW[t] = newW.getD t 0 := (List.getD_eq_getElem newW 0 ht).symm
    rw [hget, hnew_get t htl]
    have hlt10 : (W k).getD t 0 < 10 := word_bound _ _
    have hlt10j : (W k).getD j 0 < 10 := word_bound _ _
    split <;> omega
  obtain ⟨y, hyp, hwy⟩ := encode hd0_ne hbound
  rw [← hcons] at hwy
  have hylen : (word y).length = (W k).length := by rw [hwy, hnew_len]
  -- Exact value identity: `y + 10 ^ ((W k).length - 1 - j) = a (k + 1)`.
  have hy_add : y + 10 ^ ((W k).length - 1 - j) = a (k + 1) := by
    have hrev_y : Nat.digits 10 y = newW.reverse := by
      have := congrArg List.reverse hwy
      simpa [word] using this
    have hdig_k : (W k).reverse = Nat.digits 10 (a (k + 1)) := by simp [W, word]
    have hrev_set : newW.reverse =
        (Nat.digits 10 (a (k + 1))).set ((W k).length - 1 - j) ((W k).getD j 0 - 1) := by
      dsimp only [newW]
      rw [reverse_set_eq' (W k) j hj, hdig_k]
    have hp_lt : (W k).length - 1 - j < (Nat.digits 10 (a (k + 1))).length := by
      have : (Nat.digits 10 (a (k + 1))).length = (W k).length := by
        rw [← hdig_k, List.length_reverse]
      omega
    have hdig_eq : (Nat.digits 10 (a (k + 1)))[(W k).length - 1 - j]'hp_lt = (W k).getD j 0 := by
      rw [List.getD_eq_getElem _ _ hj]
      have : (W k)[j]'hj = ((W k).reverse)[(W k).length - 1 - j]'(by rw [List.length_reverse]; omega) := by
        rw [List.getElem_reverse]; congr 1; omega
      simpa [hdig_k] using this.symm
    have hpos_dig : 1 ≤ (Nat.digits 10 (a (k + 1)))[(W k).length - 1 - j]'hp_lt := by
      rw [hdig_eq]; rcases hdec with ⟨rfl, h2⟩ | ⟨_, h1⟩ <;> omega
    have hof := ofDigits_set_sub_one_eq (Nat.digits 10 (a (k + 1)))
      ((W k).length - 1 - j) hp_lt hpos_dig
    rw [Nat.ofDigits_digits, hdig_eq, ← hrev_set, ← hrev_y, Nat.ofDigits_digits] at hof
    exact hof
  have hfits : Fits (stream k) y := by
    have hk_fits : Fits (stream k) (a (k + 1)) := (step k).1.2.2
    constructor
    · intro u hu
      rw [List.length_append, hylen] at hu
      have hu_lt_cut : u < cut k := by change 2 * u < cut k + (W k).length at hu; omega
      have hku := hk_fits.1 u (by rw [List.length_append]; exact hu)
      rw [List.getD_append _ _ _ u hu_lt_cut] at hku ⊢
      by_cases hu0 : 2 * u < cut k
      · rw [List.getD_append _ _ _ _ hu0] at hku ⊢; exact hku
      · rw [List.getD_append_right _ _ _ _ (by change cut k ≤ 2 * u; omega)] at hku ⊢
        change (word y).getD (2 * u - cut k) 0 = (stream k).getD u 0
        change (W k).getD (2 * u - cut k) 0 = (stream k).getD u 0 at hku
        rw [hwy, hnew_get (2 * u - cut k) (by change 2 * u < cut k + (W k).length at hu; omega),
          if_neg (by omega)]
        exact hku
    · have hkn := hk_fits.2
      rw [Erasure.next] at hkn ⊢
      change (if 0 < (stream k ++ W k).length ∧ (stream k ++ W k).length % 2 = 0 then
        (stream k ++ W k).getD ((stream k ++ W k).length / 2) 0 else 1) ≠ 0 at hkn
      have hlen_eq : (stream k ++ word y).length = (stream k ++ W k).length := by
        rw [List.length_append, List.length_append, hylen]
      rw [hlen_eq]
      by_cases hev : 0 < (stream k ++ W k).length ∧ (stream k ++ W k).length % 2 = 0
      · rw [if_pos hev] at hkn ⊢
        have hhalf_lt : (stream k ++ W k).length / 2 < cut k := by
          rw [List.length_append]; change (cut k + (W k).length) / 2 < cut k; omega
        rw [List.getD_append _ _ _ _ hhalf_lt] at hkn ⊢
        exact hkn
      · rw [if_neg hev]; decide
  have hylt : y < a (k + 1) := by
    have : 0 < 10 ^ ((W k).length - 1 - j) := by positivity
    omega
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (earlier hyp hfits hylt)
  have hi_lt : i < k := by rwa [terms_length] at hi
  have ha_eq : a (i + 1) = y := by
    have eq := terms_getD_eq_a (n := i + 1) (N := k) (by omega) hi_lt
    rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi, he] at eq
    exact eq.symm
  exact ⟨i, hi_lt, by rw [ha_eq]; exact hy_add⟩

/-- Master minimality law for scale-`s` residue records: for every `k ≥ 10`, if `ScaleRecord k s`,
then every free digit strictly before the last `s` digits of `W k` must be minimal
(`1` at index `0`, `0` at every later free index). -/
theorem scale_record_free_digit_min {k s : ℕ} (hk : 10 ≤ k) (hrec : ScaleRecord k s)
    {j : ℕ} (hj : j < (W k).length - s) (hfree : (cut k + j) % 2 = 1) :
    (j = 0 → (W k).getD 0 0 = 1) ∧ (0 < j → (W k).getD j 0 = 0) := by
  have hj_lt : j < (W k).length := by omega
  have hpow_dvd : 10 ^ s ∣ 10 ^ ((W k).length - 1 - j) :=
    Nat.pow_dvd_pow 10 (by omega)
  constructor
  · intro hj0
    subst hj0
    have hlead : 1 ≤ (W k).getD 0 0 := by
      have hne0 : (W k).getD 0 0 ≠ 0 := lead (step k).1.1
      omega
    by_contra hne1
    obtain ⟨i, hik, hadd⟩ := free_digit_decrement_exact hk hj_lt hfree (.inl ⟨rfl, by omega⟩)
    obtain ⟨q, hq⟩ := hpow_dvd
    have hmod : a (i + 1) % 10 ^ s = a (k + 1) % 10 ^ s := by
      rw [← hadd, hq, Nat.add_mul_mod_self_left]
    have hlt : a (i + 1) < a (k + 1) := by
      have : 0 < 10 ^ ((W k).length - 1 - 0) := by positivity
      omega
    exact hrec.2.2.2 i hik hlt hmod
  · intro hj_pos
    by_contra hne0
    obtain ⟨i, hik, hadd⟩ := free_digit_decrement_exact hk hj_lt hfree (.inr ⟨hj_pos, by omega⟩)
    obtain ⟨q, hq⟩ := hpow_dvd
    have hmod : a (i + 1) % 10 ^ s = a (k + 1) % 10 ^ s := by
      rw [← hadd, hq, Nat.add_mul_mod_self_left]
    have hlt : a (i + 1) < a (k + 1) := by
      have : 0 < 10 ^ ((W k).length - 1 - j) := by positivity
      omega
    exact hrec.2.2.2 i hik hlt hmod

/-- Unconditional arrival-record parity law: for every `k ≥ 10`, every arrival record at
odd start parity `cut k % 2 = 1` MUST have leading digit `1` (`a (k + 1) < 2 * 10^(|W k| - 1)`). -/
theorem odd_cut_arrival_record_lead_one {k : ℕ} (hk : 10 ≤ k) (hodd : cut k % 2 = 1)
    (hrec : ArrivalRecord k) :
    (W k).getD 0 0 = 1 ∧ a (k + 1) < 2 * 10 ^ ((W k).length - 1) := by
  obtain ⟨hlen2, hsrec⟩ := arrivalRecord_iff_scaleRecord.mp hrec
  have h1 : (W k).getD 0 0 = 1 :=
    (scale_record_free_digit_min hk hsrec (j := 0) (by omega) (by omega)).1 rfl
  refine ⟨h1, ?_⟩
  have hpos : 1 ≤ a (k + 1) := (step k).1.1
  have hdl : (Nat.digits 10 (a (k + 1))).length = (W k).length := by unfold W word; simp
  have hlast : (Nat.digits 10 (a (k + 1)))[(W k).length - 1]'(by omega) = 1 := by
    have hget : (W k).getD 0 0 = (W k)[0]'(by omega) := List.getD_eq_getElem (W k) 0 (by omega)
    rw [h1] at hget
    have hrev : (W k)[0]'(by omega) =
        ((W k).reverse)[(W k).length - 1]'(by rw [List.length_reverse]; omega) := by
      rw [List.getElem_reverse]; congr 1; omega
    have hdig : (W k).reverse = Nat.digits 10 (a (k + 1)) := by simp [W, word]
    simpa [hdig, ← hget] using hrev.symm
  have htop : a (k + 1) / 10 ^ ((W k).length - 1) = 1 := by
    have hhi : a (k + 1) < 10 ^ (W k).length := by
      rw [← hdl]; exact Nat.lt_base_pow_length_digits (by decide : 1 < 10)
    have hq_lt : a (k + 1) / 10 ^ ((W k).length - 1) < 10 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      have hpow : 10 * 10 ^ ((W k).length - 1) = 10 ^ (W k).length := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      omega
    have hmod := digits_getElem_eq ((W k).length - 1) (a (k + 1)) (by omega)
    rw [hlast, Nat.mod_eq_of_lt hq_lt] at hmod
    exact hmod.symm
  have hdiv := (Nat.div_add_mod (a (k + 1)) (10 ^ ((W k).length - 1))).symm
  have hrem := Nat.mod_lt (a (k + 1)) (by positivity : 0 < 10 ^ ((W k).length - 1))
  rw [htop, mul_one] at hdiv
  omega

/-- Every arrival record at `k ≥ 10` with leading digit `≥ 2` MUST occur at even start parity
`cut k % 2 = 0`, with projected tape head `D (headAt k)` equal to its leading digit. -/
theorem lead_ge_two_arrival_record_even_cut {k : ℕ} (hk : 10 ≤ k) (hrec : ArrivalRecord k)
    (hlead : 2 ≤ (W k).getD 0 0) :
    cut k % 2 = 0 ∧ D (headAt k) = (W k).getD 0 0 := by
  have hev : cut k % 2 = 0 := by
    by_contra hne
    have h1 := (odd_cut_arrival_record_lead_one hk (by omega) hrec).1
    omega
  refine ⟨hev, ?_⟩
  have hlen_pos : 0 < (W k).length := by
    have := (arrivalRecord_iff_scaleRecord.mp hrec).1; omega
  have hdig := digit k 0 hlen_pos
  have hhd : 2 * headAt k = cut k := by unfold headAt; omega
  rw [Nat.add_zero, ← hhd, copied] at hdig
  exact hdig

/-- A term `k ≥ 10` whose prefix strictly before the last `s` digits has BOTH a non-minimal
even-indexed digit and a nonzero odd-indexed digit can NEVER be a scale-`s` residue record. -/
theorem rich_prefix_never_scale_record {k s : ℕ} (hk : 10 ≤ k)
    (je jo : ℕ) (hje : je < (W k).length - s) (hjo : jo < (W k).length - s)
    (hje_ev : je % 2 = 0) (hjo_odd : jo % 2 = 1)
    (hje_nm : (je = 0 ∧ 2 ≤ (W k).getD 0 0) ∨ (0 < je ∧ 1 ≤ (W k).getD je 0))
    (hjo_nz : 1 ≤ (W k).getD jo 0) :
    ¬ ScaleRecord k s := by
  intro hrec
  by_cases hpar : cut k % 2 = 0
  · have h0 := (scale_record_free_digit_min hk hrec hjo (by omega)).2 (by omega)
    omega
  · have hmin := scale_record_free_digit_min hk hrec hje (by omega)
    rcases hje_nm with ⟨rfl, h2⟩ | ⟨hgt, h1⟩
    · have := hmin.1 rfl; omega
    · have := hmin.2 hgt; omega

/-- Every permanently stuck integer `x` with leading digit `≥ 2` occurring at `k ≥ 10`
MUST occur at even start parity `cut k % 2 = 0` with `D (headAt k) = (word x).getD 0 0`. -/
theorem stuck_lead_ge_two_even_cut {x k : ℕ} (hk : 10 ≤ k) (hax : a (k + 1) = x)
    (hst : StuckVal x) (hlead : 2 ≤ (word x).getD 0 0) :
    cut k % 2 = 0 ∧ D (headAt k) = (word x).getD 0 0 := by
  obtain ⟨d, hlo, hhi, hnz, hmiss⟩ := hst
  have hrec : ArrivalRecord k :=
    ⟨d, hax ▸ hlo, hax ▸ hhi, hax ▸ hnz, fun j _ hlt hmod =>
      hmiss (a (j + 1)) (hax ▸ hlt) (hax ▸ hmod) j rfl⟩
  have hW : W k = word x := by simp [W, hax]
  rw [← hW] at hlead ⊢
  exact lead_ge_two_arrival_record_even_cut hk hrec hlead

/-- Entire stuck extension tree parity lock: if `x ≥ 1` has leading digit `≥ 2`, then EVERY
stuck decimal extension `y = 10^t * x + w` (`w < 10^t`) occurring at index `k ≥ 10` is
parity-locked to `cut k % 2 = 0` with `D (headAt k) = (word x).getD 0 0`. -/
theorem stuck_extension_tree_even_cut {x t w k : ℕ} (hx : 1 ≤ x) (hw : w < 10 ^ t)
    (hk : 10 ≤ k) (hay : a (k + 1) = 10 ^ t * x + w) (hst : StuckVal (10 ^ t * x + w))
    (hlead : 2 ≤ (word x).getD 0 0) :
    cut k % 2 = 0 ∧ D (headAt k) = (word x).getD 0 0 := by
  have hy_lead : (word (10 ^ t * x + w)).getD 0 0 = (word x).getD 0 0 := by
    -- The leading digit of `10^t * x + w` (`w < 10^t`) equals the leading digit of `x`.
    have hdx_pos : 0 < (word x).length := by
      unfold word; rw [List.length_reverse]
      have hne : Nat.digits 10 x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
      exact List.length_pos_iff.mpr hne
    have hlo_x : 10 ^ ((word x).length - 1) ≤ x :=
      ((word_length_eq_succ_iff (d := (word x).length - 1) hx).mp (by omega)).1
    have hhi_x : x < 10 ^ (word x).length := by
      have h1 := ((word_length_eq_succ_iff (d := (word x).length - 1) hx).mp (by omega)).2
      rwa [Nat.sub_add_cancel hdx_pos] at h1
    have hy_pos : 1 ≤ 10 ^ t * x + w := by
      have : 1 ≤ 10 ^ t := Nat.one_le_pow _ _ (by decide)
      nlinarith
    have hy_lo : 10 ^ (t + ((word x).length - 1)) ≤ 10 ^ t * x + w := by
      rw [pow_add]; nlinarith
    have hy_hi : 10 ^ t * x + w < 10 ^ (t + (word x).length) := by
      rw [pow_add]; nlinarith
    have hylen : (word (10 ^ t * x + w)).length = t + (word x).length := by
      have hEq : t + (word x).length = (t + ((word x).length - 1)) + 1 := by omega
      rw [hEq] at hy_hi ⊢
      exact (word_length_eq_succ_iff hy_pos).mpr ⟨hy_lo, hy_hi⟩
    have htop_eq : (10 ^ t * x + w) / 10 ^ (t + ((word x).length - 1)) =
        x / 10 ^ ((word x).length - 1) := by
      rw [pow_add, ← Nat.div_div_eq_div_mul]
      have hdiv1 : (10 ^ t * x + w) / 10 ^ t = x := by
        rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hw, zero_add]
      rw [hdiv1]
    have hlead_div (n : ℕ) (hn : 1 ≤ n) : (word n).getD 0 0 = n / 10 ^ ((word n).length - 1) := by
      have hdl : (Nat.digits 10 n).length = (word n).length := by unfold word; simp
      have hlp : 0 < (word n).length := by
        unfold word; rw [List.length_reverse]
        exact List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))
      have hq_lt : n / 10 ^ ((word n).length - 1) < 10 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        have hpow : 10 * 10 ^ ((word n).length - 1) = 10 ^ (word n).length := by
          rw [← pow_succ', Nat.sub_add_cancel hlp]
        have hhi := ((word_length_eq_succ_iff (d := (word n).length - 1) hn).mp (by omega)).2
        rw [Nat.sub_add_cancel hlp] at hhi
        omega
      have h0 : (word n).getD 0 0 = (Nat.digits 10 n)[(word n).length - 1]'(by omega) := by
        rw [List.getD_eq_getElem _ _ hlp]
        have hrev : (word n)[0]'hlp =
            ((word n).reverse)[(word n).length - 1]'(by rw [List.length_reverse]; omega) := by
          rw [List.getElem_reverse]; congr 1; omega
        have hdig : (word n).reverse = Nat.digits 10 n := by simp [word]
        simpa [hdig] using hrev
      rw [h0, digits_getElem_eq ((word n).length - 1) n (by omega), Nat.mod_eq_of_lt hq_lt]
    rw [hlead_div _ hy_pos, hlead_div _ hx, hylen,
      show t + (word x).length - 1 = t + ((word x).length - 1) by omega, htop_eq]
  rw [← hy_lead] at hlead ⊢
  exact stuck_lead_ge_two_even_cut hk hay hst hlead

end
end Suffix303
#print axioms Suffix303.arrivalRecord_iff_scaleRecord
#print axioms Suffix303.scale_record_free_digit_min
#print axioms Suffix303.odd_cut_arrival_record_lead_one
#print axioms Suffix303.lead_ge_two_arrival_record_even_cut
#print axioms Suffix303.rich_prefix_never_scale_record
#print axioms Suffix303.stuck_lead_ge_two_even_cut
#print axioms Suffix303.stuck_extension_tree_even_cut
