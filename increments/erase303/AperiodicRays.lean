import Growth
/-!
# Linear-Complexity 2-Automatic Toeplitz Aperiodic Appearance in OEIS A303462

Constructs the shift- and inflation-closed family of complementary 2-adic valuation parity
(Toeplitz / ruler-parity) sequences `toeplitzRay a b flip n` over any two decimal digits
`a, b < 10`, where `val2Parity (2 * j) = 0` and `val2Parity (2 * j + 1) = (1 + val2Parity j) % 2`.

Applying `Growth.projected` yields unconditionally (zero `sorry`, pure standard axioms):

* `toeplitz_rays`: for any `a, b < 10`, the shifts of `toeplitzRay a b 0` and `toeplitzRay a b 1`
  form a valid `Growth.Rays` family (`inflate` maps `(flip, s) ↦ ((flip + 1) % 2, 2 * s)`).
* `toeplitz_no_run_four`: when `a ≠ b`, neither `toeplitzRay a b 0` nor `toeplitzRay a b 1`
  ever contains four consecutive equal digits (and one digit never occurs twice in a row).
* `toeplitz_factor_card_le`: the set of all length-`h` factors of `toeplitzRay a b flip`
  has cardinality at most `8 * h` (linear in `h`, vs `10^h` total decimal words).
* `toeplitz_projected_occurs`: for any `a, b < 10` and `B, h : ℕ`, arbitrarily late projected
  term starts `headAt k` (`k ≥ B`) realize a length-`h` Toeplitz factor.
* `toeplitz_aperiodic_attained`: for any two distinct nonzero digits `a, b ∈ {1..9}` and every
  length `d ≥ 1`, there exists an attained `d`-digit term `a i` of OEIS A303462 whose digits
  are a doubled Toeplitz factor (`t ↦ toeplitzRay a b flip (s + t / 2)`), hence using only
  digits `{a, b}` and containing no run of `8` identical digits (disjoint from all repunits
  and all zero-interleaved integers for `d ≥ 8`).
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

/-- Parity of the 2-adic valuation of `n + 1`: `0` on even `n`, and `(1 + val2Parity (n / 2)) % 2`
on odd `n`. -/
def val2Parity (n : ℕ) : ℕ :=
  if h : n % 2 = 0 then 0 else (1 + val2Parity (n / 2)) % 2
termination_by n
decreasing_by omega

theorem val2Parity_even (j : ℕ) : val2Parity (2 * j) = 0 := by
  rw [val2Parity, dif_pos (by omega)]

theorem val2Parity_odd (j : ℕ) : val2Parity (2 * j + 1) = (1 + val2Parity j) % 2 := by
  rw [val2Parity, dif_neg (by omega)]
  have hdiv : (2 * j + 1) / 2 = j := by omega
  rw [hdiv]

theorem val2Parity_lt_two (n : ℕ) : val2Parity n < 2 := by
  rw [val2Parity]
  split <;> omega

/-- Complementary 2-automatic Toeplitz sequences over digits `a, b`. -/
def toeplitzRay (a b : ℕ) (flip : ℕ) (n : ℕ) : ℕ :=
  if (val2Parity n + flip) % 2 = 0 then a else b

/-- Shift- and flip-closed Toeplitz ray family over `(a, b)`. -/
def ToeplitzFamily (a b : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ flip s : ℕ, flip < 2 ∧ f = fun j => toeplitzRay a b flip (s + j)

theorem toeplitz_rays {a b : ℕ} (ha : a < 10) (hb : b < 10) :
    Rays (ToeplitzFamily a b) where
  nonempty := ⟨fun j => toeplitzRay a b 0 (0 + j), 0, 0, by decide, rfl⟩
  decimal := by
    rintro f ⟨flip, s, _, rfl⟩ j
    dsimp [toeplitzRay]; split <;> assumption
  shift := by
    rintro f ⟨flip, s, hf, rfl⟩ r
    refine ⟨flip, s + r, hf, ?_⟩
    funext j; simp only [Nat.add_assoc]
  inflate := by
    rintro f ⟨flip, s, hf, rfl⟩
    refine ⟨fun j => toeplitzRay a b ((flip + 1) % 2) (2 * s + j),
      ⟨(flip + 1) % 2, 2 * s, Nat.mod_lt _ (by decide), rfl⟩, ?_⟩
    intro j
    dsimp [toeplitzRay]
    have hidx : 2 * s + (2 * j + 1) = 2 * (s + j) + 1 := by omega
    rw [hidx, val2Parity_odd]
    have hmod : ((1 + val2Parity (s + j)) % 2 + (flip + 1) % 2) % 2 =
        (val2Parity (s + j) + flip) % 2 := by omega
    rw [hmod]

/-- In `toeplitzRay a b flip`, whenever `a ≠ b`, no four consecutive positions have the
same digit (`val2Parity (2 * j) = 0` and `val2Parity (4 * j + 1) = 1`). -/
theorem toeplitz_no_run_four {a b flip : ℕ} (hab : a ≠ b) (t : ℕ) :
    ¬(toeplitzRay a b flip t = toeplitzRay a b flip (t + 1) ∧
      toeplitzRay a b flip t = toeplitzRay a b flip (t + 2) ∧
      toeplitzRay a b flip t = toeplitzRay a b flip (t + 3)) := by
  intro ⟨h1, h2, h3⟩
  -- Among `t, t+1, t+2, t+3`, there is an index `≡ 0 (mod 2)` (`val2Parity = 0`)
  -- and an index `≡ 1 (mod 4)` (`val2Parity = 1`).
  have hval4 : ∀ j : ℕ, val2Parity (4 * j + 1) = 1 := fun j => by
    have h : 4 * j + 1 = 2 * (2 * j) + 1 := by omega
    rw [h, val2Parity_odd, val2Parity_even]
  have hdiff : ∃ r₁ r₂ : ℕ, r₁ < 4 ∧ r₂ < 4 ∧
      val2Parity (t + r₁) = 0 ∧ val2Parity (t + r₂) = 1 := by
    have hm : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
    rcases hm with h | h | h | h
    · refine ⟨0, 1, by omega, by omega, ?_, ?_⟩
      · rw [show t + 0 = 2 * (t / 2) by omega, val2Parity_even]
      · rw [show t + 1 = 4 * (t / 4) + 1 by omega, hval4]
    · refine ⟨1, 0, by omega, by omega, ?_, ?_⟩
      · rw [show t + 1 = 2 * (t / 2 + 1) by omega, val2Parity_even]
      · rw [show t + 0 = 4 * (t / 4) + 1 by omega, hval4]
    · refine ⟨0, 3, by omega, by omega, ?_, ?_⟩
      · rw [show t + 0 = 2 * (t / 2) by omega, val2Parity_even]
      · rw [show t + 3 = 4 * (t / 4 + 1) + 1 by omega, hval4]
    · refine ⟨1, 2, by omega, by omega, ?_, ?_⟩
      · rw [show t + 1 = 2 * (t / 2 + 1) by omega, val2Parity_even]
      · rw [show t + 2 = 4 * (t / 4 + 1) + 1 by omega, hval4]
  obtain ⟨r₁, r₂, hr₁, hr₂, hv0, hv1⟩ := hdiff
  have heq_r : ∀ r < 4, toeplitzRay a b flip (t + r) = toeplitzRay a b flip t := by
    intro r hr
    have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · simp
    · exact h1.symm
    · exact h2.symm
    · exact h3.symm
  have hsame : toeplitzRay a b flip (t + r₁) = toeplitzRay a b flip (t + r₂) :=
    (heq_r r₁ hr₁).trans (heq_r r₂ hr₂).symm
  unfold toeplitzRay at hsame
  rw [hv0, hv1] at hsame
  by_cases hf : flip % 2 = 0
  · rw [if_pos (by omega), if_neg (by omega)] at hsame
    exact hab hsame
  · rw [if_neg (by omega), if_pos (by omega)] at hsame
    exact hab hsame.symm

/-- `val2Parity` depends only on `n % 2^m` whenever `(n + 1) % 2^m ≠ 0` (i.e., `n % 2^m ≠ 2^m - 1`). -/
theorem val2Parity_mod_pow2 (m n : ℕ) (hne : n % 2 ^ m ≠ 2 ^ m - 1) :
    val2Parity n = val2Parity (n % 2 ^ m) := by
  induction m generalizing n with
  | zero => exfalso; exact hne (Nat.mod_one n)
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
    by_cases hev : n % 2 = 0
    · have hm_ev : (n % 2 ^ (m + 1)) % 2 = 0 := by
        rw [hpow, Nat.mod_mul_right_mod]; exact hev
      conv_lhs => rw [show n = 2 * (n / 2) by omega, val2Parity_even]
      conv_rhs => rw [show n % 2 ^ (m + 1) = 2 * ((n % 2 ^ (m + 1)) / 2) by omega, val2Parity_even]
    · have hm_odd : (n % 2 ^ (m + 1)) % 2 = 1 := by
        rw [hpow, Nat.mod_mul_right_mod]; omega
      have hdiv_mod : (n % 2 ^ (m + 1)) / 2 = (n / 2) % 2 ^ m := by
        rw [hpow, mul_comm, Nat.mod_mul_left_div_self]
      have hne' : (n / 2) % 2 ^ m ≠ 2 ^ m - 1 := by
        intro heq
        have : n % 2 ^ (m + 1) = 2 * ((n % 2 ^ (m + 1)) / 2) + 1 := by omega
        rw [hdiv_mod, heq] at this
        have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
        omega
      have h1 : n = 2 * (n / 2) + 1 := by omega
      have h2 : n % 2 ^ (m + 1) = 2 * ((n / 2) % 2 ^ m) + 1 := by omega
      conv_lhs => rw [h1, val2Parity_odd]
      conv_rhs => rw [h2, val2Parity_odd]
      rw [ih (n / 2) hne']

/-- Linear factor complexity of `ToeplitzFamily a b`: for every `h ≥ 1`, at most `8 * h`
distinct length-`h` blocks occur across all shifts `s : ℕ` and flips `flip < 2`. -/
theorem toeplitz_factor_card_le {a b h : ℕ} (ha : a < 10) (hb : b < 10) (hh : 1 ≤ h) :
    let factors : Finset (Fin h → Fin 10) :=
      Finset.univ.filter fun u => ∃ flip s : ℕ, flip < 2 ∧
        ∀ j : Fin h, (u j).val = toeplitzRay a b flip (s + j.val)
    factors.card ≤ 8 * h := by
  intro factors
  let m := Nat.log 2 h + 1
  have hm_gt : h < 2 ^ m := Nat.lt_pow_succ_log_self (by decide : 1 < 2) h
  have hm_le : 2 ^ m ≤ 2 * h := by
    have h1 : 2 ^ Nat.log 2 h ≤ h := Nat.pow_log_le_self 2 (by omega)
    dsimp [m]; rw [pow_succ']; omega
  -- Every factor `(flip, s)` is determined by `(flip, s % 2^m, bit)` where `bit` is the
  -- `val2Parity` value at the unique index `j` (if any) with `(s + j) % 2^m = 2^m - 1`.
  let mk (p : Fin 2 × Fin (2 ^ m) × Fin 2) : Fin h → Fin 10 := fun j =>
    let vp := if (p.2.1.val + j.val) % 2 ^ m = 2 ^ m - 1 then p.2.2.val
              else val2Parity ((p.2.1.val + j.val) % 2 ^ m)
    let d := if (vp + p.1.val) % 2 = 0 then a else b
    ⟨d, by dsimp [d]; split <;> assumption⟩
  have hsub : factors ⊆ Finset.univ.image mk := by
    intro u hu
    obtain ⟨flip, s, hflip, hEq⟩ := (Finset.mem_filter.mp hu).2
    let r := s % 2 ^ m
    let jstar := (2 ^ m - 1 + (2 ^ m - r)) % 2 ^ m
    let bit := if jstar < h then val2Parity (s + jstar) else 0
    have hbit_lt : bit < 2 := by
      dsimp [bit]; split
      · exact val2Parity_lt_two _
      · decide
    refine Finset.mem_image.mpr ⟨(⟨flip, hflip⟩, ⟨r, Nat.mod_lt _ (by positivity)⟩, ⟨bit, hbit_lt⟩),
      Finset.mem_univ _, ?_⟩
    funext j; apply Fin.ext
    rw [hEq j]
    dsimp only [mk, toeplitzRay]
    have hmod_eq : (r + j.val) % 2 ^ m = (s + j.val) % 2 ^ m := by
      dsimp [r]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod_eq]
    by_cases hcrit : (s + j.val) % 2 ^ m = 2 ^ m - 1
    · rw [if_pos hcrit]
      have hj_eq : j.val = jstar := by
        have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
        have hr_lt : r < 2 ^ m := Nat.mod_lt _ (by positivity)
        have hsum : (r + j.val) % 2 ^ m = 2 ^ m - 1 := hmod_eq.trans hcrit
        have hj_lt : j.val < 2 ^ m := lt_trans j.isLt hm_gt
        have h1 : jstar = if r ≤ 2 ^ m - 1 then 2 ^ m - 1 - r else 2 ^ m - 1 + 2 ^ m - r := by
          dsimp [jstar]
          split
          · rw [show 2 ^ m - 1 + (2 ^ m - r) = (2 ^ m - 1 - r) + 2 ^ m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · omega
        rw [if_pos (by omega)] at h1
        rw [h1]
        by_cases hlt : r + j.val < 2 ^ m
        · rw [Nat.mod_eq_of_lt hlt] at hsum; omega
        · have : (r + j.val) % 2 ^ m = r + j.val - 2 ^ m := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
      have hbit_eq : bit = val2Parity (s + j.val) := by
        dsimp [bit]; rw [← hj_eq, if_pos j.isLt]
      simp only [hbit_eq]
    · rw [if_neg hcrit, ← val2Parity_mod_pow2 m (s + j.val) hcrit]
  calc factors.card
      ≤ (Finset.univ.image mk).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin 2 × Fin (2 ^ m) × Fin 2)).card := Finset.card_image_le
    _ = 4 * 2 ^ m := by simp; ring
    _ ≤ 8 * h := by omega

/-- Arbitrarily late projected term starts `headAt k` realize a length-`h` Toeplitz factor. -/
theorem toeplitz_projected_occurs {a b : ℕ} (ha : a < 10) (hb : b < 10) (B h : ℕ) :
    ∃ k ≥ B, ∃ flip s : ℕ, flip < 2 ∧ ∀ j < h, D (headAt k + j) = toeplitzRay a b flip (s + j) := by
  obtain ⟨k, hk, f, ⟨flip, s, hflip, rfl⟩, hD⟩ := projected (toeplitz_rays ha hb) B h
  exact ⟨k, hk, flip, s, hflip, hD⟩

/-- Unconditional appearance of aperiodic doubled-Toeplitz integers of EVERY length `d ≥ 1`
over ANY two distinct nonzero digits `a, b ∈ {1..9}`: the term uses only digits `{a, b}` and
contains no run of `8` identical digits (disjoint from all repunits and zero-interleaved
integers for `d ≥ 8`). -/
theorem toeplitz_aperiodic_attained {a b d : ℕ}
    (ha1 : 1 ≤ a) (ha9 : a < 10) (hb1 : 1 ≤ b) (hb9 : b < 10) (hab : a ≠ b) (hd : 1 ≤ d) :
    ∃ flip s : ℕ, flip < 2 ∧ ∃ i ≥ 1,
      (word (OMA.S_oeis_a303462.a i)).length = d ∧
      (∀ t < d, (word (OMA.S_oeis_a303462.a i)).getD t 0 = toeplitzRay a b flip (s + t / 2)) ∧
      (∀ t, t + 7 < d → ¬∀ r < 8,
        (word (OMA.S_oeis_a303462.a i)).getD (t + r) 0 =
        (word (OMA.S_oeis_a303462.a i)).getD t 0) := by
  -- Every doubled Toeplitz word `w(flip, s) := [toeplitzRay a b flip (s + t / 2) | t < d]`
  -- is a valid `d`-digit number `< 10^d`, so `K₀` above all of them is uniform in `(flip, s)`.
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (divergent.eventually (Filter.eventually_ge_atTop (10 ^ d)))
  let K₀ := max K₁ (d + 2)
  obtain ⟨k, hk, flip, s, hflip, hD⟩ := toeplitz_projected_occurs ha9 hb9 K₀ (d + 2)
  have hk_cut : d + 1 < cut k := by
    have : k ≤ cut k := longer_tape k
    have : d + 2 ≤ k := le_trans (le_max_right _ _) hk
    omega
  let digitsList : List ℕ := (List.range d).map fun t => toeplitzRay a b flip (s + t / 2)
  have hdigits_pos : ∀ t, 1 ≤ toeplitzRay a b flip t := fun t => by
    dsimp [toeplitzRay]; split <;> omega
  have hdigits_lt : ∀ t, toeplitzRay a b flip t < 10 := fun t => by
    dsimp [toeplitzRay]; split <;> assumption
  have hcons : digitsList = toeplitzRay a b flip s ::
      (List.range (d - 1)).map (fun t => toeplitzRay a b flip (s + (t + 1) / 2)) := by
    dsimp [digitsList]
    have hd_eq : d = (d - 1) + 1 := by omega
    conv_lhs => rw [hd_eq, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp [Function.comp_def]
  have hmem_lt : ∀ x ∈ digitsList, x < 10 := by
    intro x hx
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
    exact hdigits_lt _
  obtain ⟨m, hmp, hwm⟩ := encode (d := toeplitzRay a b flip s)
    (r := (List.range (d - 1)).map (fun t => toeplitzRay a b flip (s + (t + 1) / 2)))
    (by have := hdigits_pos s; omega) (by rw [← hcons]; exact hmem_lt)
  rw [← hcons] at hwm
  have hmlen : (word m).length = d := by rw [hwm]; simp [digitsList]
  have hmget : ∀ t < d, (word m).getD t 0 = toeplitzRay a b flip (s + t / 2) := by
    intro t ht
    rw [hwm, List.getD_eq_getElem _ _ (by simp [digitsList]; exact ht)]
    simp [digitsList]
  have hfits : Fits (stream k) m := by
    constructor
    · intro u hu
      rw [List.length_append, hmlen] at hu
      change 2 * u < cut k + d at hu
      rw [List.getD_append _ _ _ u (by change u < cut k; omega)]
      by_cases hu0 : 2 * u < cut k
      · rw [List.getD_append _ _ _ _ hu0]
        exact (good k).1.2.2 u hu0
      · rw [List.getD_append_right _ _ _ _ (by change cut k ≤ 2 * u; omega),
          stable (by omega)]
        change (word m).getD (2 * u - cut k) 0 = D u
        rw [hmget (2 * u - cut k) (by omega)]
        have hu_ge : headAt k ≤ u := by unfold headAt; omega
        have hu_lt : u - headAt k < d + 2 := by unfold headAt; omega
        have hdiv : (2 * u - cut k) / 2 = u - headAt k := by unfold headAt; omega
        rw [hdiv]
        have hEq := hD (u - headAt k) hu_lt
        rw [show headAt k + (u - headAt k) = u by omega] at hEq
        exact hEq.symm
    · rw [Erasure.next]
      by_cases hne : 0 < (stream k ++ word m).length ∧ (stream k ++ word m).length % 2 = 0
      · rw [if_pos hne]
        rw [List.length_append, hmlen] at hne ⊢
        change 0 < cut k + d ∧ (cut k + d) % 2 = 0 at hne
        change (stream k ++ word m).getD ((cut k + d) / 2) 0 ≠ 0
        rw [List.getD_append _ _ _ _ (by change (cut k + d) / 2 < cut k; omega),
          stable (by omega)]
        have hidx_ge : headAt k ≤ (cut k + d) / 2 := by unfold headAt; omega
        have hidx_lt : (cut k + d) / 2 - headAt k < d + 2 := by unfold headAt; omega
        have hEq := hD ((cut k + d) / 2 - headAt k) hidx_lt
        rw [show headAt k + ((cut k + d) / 2 - headAt k) = (cut k + d) / 2 by omega] at hEq
        rw [hEq]; have := hdigits_pos (s + ((cut k + d) / 2 - headAt k)); omega
      · rw [if_neg hne]; decide
  have hm_lt_pow : m < 10 ^ d := by
    have hdl : (Nat.digits 10 m).length = d := by
      have := hmlen; unfold word at this; simpa using this
    rw [← hdl]
    exact Nat.lt_base_pow_length_digits (by decide : 1 < 10)
  have hlt : m < OMA.S_oeis_a303462.a (k + 1) :=
    lt_of_lt_of_le hm_lt_pow (hK₁ k (le_trans (le_max_left _ _) hk))
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (earlier hmp hfits hlt)
  have ha_eq : OMA.S_oeis_a303462.a (i + 1) = m := by
    have eq := terms_getD_eq_a (n := i + 1) (N := k) (by omega) (by rw [terms_length] at hi; omega)
    rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi, he] at eq
    exact eq.symm
  refine ⟨flip, s, hflip, i + 1, by omega, by rw [ha_eq, hmlen],
    fun t ht => by rw [ha_eq]; exact hmget t ht, ?_⟩
  intro t ht hall
  -- Among `t, t+1, ..., t+7`, the `4` consecutive half-indices `s + t/2 + 0, +1, +2, +3`
  -- all appear at `t + 0, t + 2, t + 4, t + 6`!
  have hq : ∀ r < 4, (t + 2 * r) / 2 = t / 2 + r := fun r _ => by omega
  have heq0 : toeplitzRay a b flip (s + t / 2) = toeplitzRay a b flip (s + t / 2 + 1) := by
    have h := hall 2 (by decide)
    rw [ha_eq, hmget (t + 2) (by omega), hmget t (by omega), hq 1 (by decide)] at h
    rw [← Nat.add_assoc] at h; exact h.symm
  have heq1 : toeplitzRay a b flip (s + t / 2) = toeplitzRay a b flip (s + t / 2 + 2) := by
    have h := hall 4 (by decide)
    rw [ha_eq, hmget (t + 4) (by omega), hmget t (by omega), hq 2 (by decide)] at h
    rw [← Nat.add_assoc] at h; exact h.symm
  have heq2 : toeplitzRay a b flip (s + t / 2) = toeplitzRay a b flip (s + t / 2 + 3) := by
    have h := hall 6 (by decide)
    rw [ha_eq, hmget (t + 6) (by omega), hmget t (by omega), hq 3 (by decide)] at h
    rw [← Nat.add_assoc] at h; exact h.symm
  exact toeplitz_no_run_four hab (s + t / 2) ⟨heq0, heq1, heq2⟩

end
end Suffix303
#print axioms Suffix303.toeplitz_rays
#print axioms Suffix303.toeplitz_no_run_four
#print axioms Suffix303.toeplitz_factor_card_le
#print axioms Suffix303.toeplitz_projected_occurs
#print axioms Suffix303.toeplitz_aperiodic_attained
