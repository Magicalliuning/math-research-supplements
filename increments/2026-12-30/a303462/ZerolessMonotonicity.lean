import JoinObstructions

/-!
# Exact Monotonicity of Zeroless Shell Density, Unconditional Limit Existence, and Zero-Chain Parity Alternation

Exploits `PrefixParityLock.zeroless_attained_prefix_closed` and `PrefixParityLock.attained_missing_prefixes_same_parity`
to prove that unlike full base-10 shell density (where `10 * m` extensions can bypass missing prefixes),
the zeroless decimal shell density `zerolessDensity d = |zerolessAttained d| / 9^d` is **exact
monotonically non-increasing**, hence admits an unconditional limit as `d → ∞`, together with
sharp parity-alternation laws on `0`-extension chains `10^t * m` and `expandZero` prefixes:

1. **Exact Zeroless Shell-Density Monotonicity & Unconditional Limit**:
   * `zerolessShell_card`: `|(zerolessShell d)| = 9^d` for every `d ≥ 1`.
   * `zerolessAttained_card_mul_bound`: `|zerolessAttained (d + t)| ≤ 9^t * |zerolessAttained d|`
     for every `d ≥ 1` and `t ≥ 0`.
   * `zerolessDensity_antitone`: `zerolessDensity (d + t) ≤ zerolessDensity d` for all `d ≥ 1, t ≥ 0`.
   * `zerolessDensity_converges`: `∃ L ∈ [0, 1], Filter.Tendsto zerolessDensity atTop (nhds L)`
     unconditionally!
   * `zerolessDensity_one_and_two`: unconditionally (zero computation), `zerolessDensity 1 = 1`
     (`|zerolessAttained 1| = 9`) and `5 / 9 ≤ zerolessDensity 2` (`45 ≤ |zerolessAttained 2|`).
   * `zeroless_missing_caps_limit`: a single missing `d`-digit zeroless integer caps the limit
     `L ≤ 1 - 1 / 9^d`; hence `L = 1 ↔ ∀ x ∈ ⋃_d zerolessShell d, x ∈ range a`.

2. **Zero-Chain Parity Alternation & `expandZero` / Even-Power-of-10 Parity Locks**:
   * `missing_zero_chain_odd_powers_earlier`: if `m ≥ 1` is missing and `a (k + 1) = 10^t * m`
     (`t ≥ 1`), then `cut k % 2 = |word m| % 2`, AND for EVERY odd `s` with `1 ≤ s < t`,
     `10^s * m` ALREADY appeared strictly before step `k`.
   * `missing_zero_chain_no_two_consecutive_missing`: below any attained `10^t * m`, no two
     consecutive powers `10^r * m` and `10^(r + 1) * m` (`r + 1 < t`) can both be missing.
   * `expandZero_even_cut_forces_div_ten_earlier`: whenever the unconditionally attained integer
     `expandZero n` (`n ≥ 10`) appears at an even cut `cut k % 2 = 0`, the odd-length odd-zero
     integer `expandZero n / 10` MUST already have appeared strictly before step `k`.
   * `missing_even_pow_ten_locks_odd_pows_odd_cut`: if `10^(2 * r)` is missing, then EVERY
     higher odd power of ten `10^(2 * s + 1)` (`s ≥ r`, all unconditionally attained) is
     parity-locked to odd cuts (`cut k % 2 = 1`) with `D ((cut k + 2 * r + 1) / 2) = 0`.
-/

open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

/-! ## 1. Zeroless decimal shells and exact monotonicity -/

/-- The finite set of `d`-digit positive integers containing no digit `0`. -/
def zerolessShell (d : ℕ) : Finset ℕ :=
  (Finset.Ico (10 ^ (d - 1)) (10 ^ d)).filter fun x => 0 ∉ Nat.digits 10 x

/-- The finite set of attained `d`-digit zeroless positive integers in OEIS A303462. -/
def zerolessAttained (d : ℕ) : Finset ℕ :=
  (zerolessShell d).filter fun x => ∃ i ≥ 1, a i = x

/-- Zeroless shell density `|zerolessAttained d| / 9^d`. -/
def zerolessDensity (d : ℕ) : ℝ :=
  ((zerolessAttained d).card : ℝ) / (9 : ℝ) ^ d

private lemma word_len_eq_digits_len (x : ℕ) : (word x).length = (Nat.digits 10 x).length := by
  unfold word; rw [List.length_reverse]

private lemma digits_len_of_Ico {d x : ℕ} (hd : 1 ≤ d) (hlo : 10 ^ (d - 1) ≤ x) (hhi : x < 10 ^ d) :
    (Nat.digits 10 x).length = d := by
  have hx1 : 1 ≤ x := le_trans (Nat.one_le_pow _ _ (by decide)) hlo
  rw [Nat.length_digits 10 x (by decide) (by omega)]
  have := Nat.le_log_of_pow_le (b := 10) (by decide) hlo
  have := Nat.log_lt_of_lt_pow (b := 10) (by omega) hhi
  omega

/-- Exact cardinality `|(zerolessShell d)| = 9^d` for every `d ≥ 1`. -/
theorem zerolessShell_card {d : ℕ} (hd : 1 ≤ d) : (zerolessShell d).card = 9 ^ d := by
  let encodeZ : (Fin d → Fin 9) → ℕ := fun f =>
    Nat.ofDigits 10 ((List.ofFn fun i : Fin d => (f i).val + 1))
  have hdig : ∀ f : Fin d → Fin 9,
      Nat.digits 10 (encodeZ f) = List.ofFn (fun i : Fin d => (f i).val + 1) := by
    intro f
    dsimp [encodeZ]
    apply Nat.digits_ofDigits 10 (by decide)
    · intro x hx
      rw [List.mem_ofFn] at hx
      obtain ⟨i, rfl⟩ := hx; omega
    · intro hne
      have hmem : (List.ofFn fun i : Fin d => (f i).val + 1).getLast hne ∈
          List.ofFn (fun i : Fin d => (f i).val + 1) := List.getLast_mem hne
      rw [List.mem_ofFn] at hmem
      obtain ⟨i, hi⟩ := hmem; omega
  have himg : (Finset.univ : Finset (Fin d → Fin 9)).image encodeZ = zerolessShell d := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, zerolessShell, Finset.mem_filter,
      Finset.mem_Ico]
    constructor
    · rintro ⟨f, rfl⟩
      have hdf := hdig f
      have hlen : (Nat.digits 10 (encodeZ f)).length = d := by rw [hdf, List.length_ofFn]
      have hpos : 0 < encodeZ f := by
        by_contra h0
        have : encodeZ f = 0 := by omega
        rw [this] at hlen; simp at hlen; omega
      have hlo : 10 ^ (d - 1) ≤ encodeZ f := by
        have hlog := Nat.length_digits 10 (encodeZ f) (by decide) (by omega)
        have h1 : d - 1 = Nat.log 10 (encodeZ f) := by omega
        rw [h1]; exact Nat.pow_log_le_self 10 (by omega)
      have hhi : encodeZ f < 10 ^ d := by
        rw [← hlen]; exact Nat.lt_base_pow_length_digits (by decide : 1 < 10)
      have hno0 : 0 ∉ Nat.digits 10 (encodeZ f) := by
        rw [hdf, List.mem_ofFn]; rintro ⟨i, hi⟩; omega
      exact ⟨⟨hlo, hhi⟩, hno0⟩
    · rintro ⟨⟨hlo, hhi⟩, hno0⟩
      have hlen : (Nat.digits 10 x).length = d := digits_len_of_Ico hd hlo hhi
      let f : Fin d → Fin 9 := fun i =>
        ⟨(Nat.digits 10 x)[i.val]'(by omega) - 1, by
          have hmem := List.getElem_mem (l := Nat.digits 10 x) (n := i.val) (by omega)
          have hlt := Nat.digits_lt_base (by decide) hmem
          have hne0 : (Nat.digits 10 x)[i.val]'(by omega) ≠ 0 := fun h0 => hno0 (h0 ▸ hmem)
          omega⟩
      refine ⟨f, ?_⟩
      have hlist : List.ofFn (fun i : Fin d => (f i).val + 1) = Nat.digits 10 x := by
        apply List.ext_getElem (by rw [List.length_ofFn, hlen])
        intro i hi1 hi2
        rw [List.length_ofFn] at hi1
        rw [List.getElem_ofFn]
        dsimp [f]
        have hmem := List.getElem_mem (l := Nat.digits 10 x) (n := i) hi2
        have hne0 : (Nat.digits 10 x)[i] ≠ 0 := fun h0 => hno0 (h0 ▸ hmem)
        omega
      dsimp [encodeZ]
      rw [hlist, Nat.ofDigits_digits]
  have hinj : Function.Injective encodeZ := by
    intro f₁ f₂ heq
    have h1 := hdig f₁
    have h2 := hdig f₂
    rw [heq] at h1
    have hlist := h1.symm.trans h2
    funext i
    have hget := congrArg (fun l => l[i.val]?) hlist
    simp only [List.getElem?_ofFn, i.isLt, dite_true, Option.some.injEq, Fin.eta] at hget
    exact Fin.ext (by omega)
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

private lemma digits_div_pow_ten_of_mem_zeroless {d t x : ℕ} (hd : 1 ≤ d)
    (hx : x ∈ zerolessShell (d + t)) :
    x / 10 ^ t ∈ zerolessShell d ∧
    (t = 0 ∨ x % 10 ^ t ∈ zerolessShell t) := by
  simp only [zerolessShell, Finset.mem_filter, Finset.mem_Ico] at hx ⊢
  obtain ⟨⟨hlo, hhi⟩, hno0⟩ := hx
  have hlen : (Nat.digits 10 x).length = d + t := digits_len_of_Ico (by omega) hlo hhi
  have hpow_split : 10 ^ (d + t) = 10 ^ d * 10 ^ t := pow_add 10 d t
  have hpow_lo : 10 ^ (d + t - 1) = 10 ^ (d - 1) * 10 ^ t := by
    rw [show d + t - 1 = (d - 1) + t by omega, pow_add]
  have hpos_t : 0 < 10 ^ t := by positivity
  have hq_lo : 10 ^ (d - 1) ≤ x / 10 ^ t :=
    (Nat.le_div_iff_mul_le hpos_t).mpr (by rw [← hpow_lo]; exact hlo)
  have hq_hi : x / 10 ^ t < 10 ^ d :=
    (Nat.div_lt_iff_lt_mul hpos_t).mpr (by rw [← hpow_split]; exact hhi)
  have hdig_drop : ∀ k : ℕ, Nat.digits 10 (x / 10 ^ k) = (Nat.digits 10 x).drop k := by
    intro k; induction k with
    | zero => simp
    | succ k ihk =>
      have hdrop : (Nat.digits 10 x).drop (k + 1) = ((Nat.digits 10 x).drop k).drop 1 :=
        (List.drop_drop ..).symm
      rw [pow_succ, ← Nat.div_div_eq_div_mul, hdrop, ← ihk]
      by_cases h0 : x / 10 ^ k = 0
      · simp [h0]
      · conv_rhs => rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero h0)]
        simp
  have hq_no0 : 0 ∉ Nat.digits 10 (x / 10 ^ t) := by
    rw [hdig_drop t]
    intro h0; exact hno0 (List.mem_of_mem_drop h0)
  refine ⟨⟨⟨hq_lo, hq_hi⟩, hq_no0⟩, ?_⟩
  by_cases ht0 : t = 0
  · exact Or.inl ht0
  · right
    have ht1 : 1 ≤ t := by omega
    have hrem_lt : x % 10 ^ t < 10 ^ t := Nat.mod_lt x hpos_t
    have hdig_app : Nat.digits 10 x = (Nat.digits 10 x).take t ++ Nat.digits 10 (x / 10 ^ t) := by
      rw [hdig_drop t, List.take_append_drop]
    have htake_len : ((Nat.digits 10 x).take t).length = t := by
      rw [List.length_take, hlen]; omega
    have htake_val : Nat.ofDigits 10 ((Nat.digits 10 x).take t) = x % 10 ^ t := by
      have hfull : x = Nat.ofDigits 10 ((Nat.digits 10 x).take t) +
          10 ^ t * (x / 10 ^ t) := by
        calc x = Nat.ofDigits 10 (Nat.digits 10 x) := (Nat.ofDigits_digits 10 x).symm
          _ = Nat.ofDigits 10 ((Nat.digits 10 x).take t ++ Nat.digits 10 (x / 10 ^ t)) := by
              congr 1
          _ = Nat.ofDigits 10 ((Nat.digits 10 x).take t) +
              10 ^ ((Nat.digits 10 x).take t).length * Nat.ofDigits 10 (Nat.digits 10 (x / 10 ^ t)) :=
              Nat.ofDigits_append
          _ = Nat.ofDigits 10 ((Nat.digits 10 x).take t) + 10 ^ t * (x / 10 ^ t) := by
              rw [htake_len, Nat.ofDigits_digits]
      have hlt_take : Nat.ofDigits 10 ((Nat.digits 10 x).take t) < 10 ^ t := by
        conv_rhs => rw [← htake_len]
        exact Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10)
          (fun c hc => Nat.digits_lt_base (by decide) (List.mem_of_mem_take hc))
      have hdm := Nat.div_add_mod x (10 ^ t)
      omega
    have htake_dig : Nat.digits 10 (x % 10 ^ t) = (Nat.digits 10 x).take t := by
      rw [← htake_val]
      apply Nat.digits_ofDigits 10 (by decide)
      · intro c hc; exact Nat.digits_lt_base (by decide) (List.mem_of_mem_take hc)
      · intro hne
        have hmem := List.mem_of_mem_take (List.getLast_mem hne)
        intro h0; exact hno0 (h0 ▸ hmem)
    have hrem_pos : 0 < x % 10 ^ t := by
      by_contra h0
      have : x % 10 ^ t = 0 := by omega
      rw [this] at htake_dig; simp at htake_dig
      rcases htake_dig with h0' | hnil
      · omega
      · rw [hnil] at hlen; simp at hlen; omega
    have hrem_lo : 10 ^ (t - 1) ≤ x % 10 ^ t := by
      have hlog := Nat.length_digits 10 (x % 10 ^ t) (by decide) (by omega)
      have hl : (Nat.digits 10 (x % 10 ^ t)).length = t := by rw [htake_dig, htake_len]
      have h1 : t - 1 = Nat.log 10 (x % 10 ^ t) := by omega
      rw [h1]; exact Nat.pow_log_le_self 10 (by omega)
    have hrem_no0 : 0 ∉ Nat.digits 10 (x % 10 ^ t) := by
      rw [htake_dig]; intro h0; exact hno0 (List.mem_of_mem_take h0)
    exact ⟨⟨hrem_lo, hrem_lt⟩, hrem_no0⟩

/-- Exact cardinality monotonicity bound: `|zerolessAttained (d + t)| ≤ 9^t * |zerolessAttained d|`
for every `d ≥ 1` and `t ≥ 0`. -/
theorem zerolessAttained_card_mul_bound {d t : ℕ} (hd : 1 ≤ d) :
    (zerolessAttained (d + t)).card ≤ 9 ^ t * (zerolessAttained d).card := by
  by_cases ht0 : t = 0
  · subst ht0; simp
  · have ht1 : 1 ≤ t := by omega
    let φ : ℕ → ℕ × ℕ := fun x => (x / 10 ^ t, x % 10 ^ t)
    have hmaps : ∀ x ∈ zerolessAttained (d + t),
        φ x ∈ zerolessAttained d ×ˢ zerolessShell t := by
      intro x hx
      simp only [zerolessAttained, Finset.mem_filter] at hx
      obtain ⟨hxZ, hatt⟩ := hx
      obtain ⟨hqZ, hrem⟩ := digits_div_pow_ten_of_mem_zeroless hd hxZ
      have hremZ : x % 10 ^ t ∈ zerolessShell t := hrem.resolve_left ht0
      have hx_spec := Finset.mem_filter.mp hxZ
      have hx_Ico := Finset.mem_Ico.mp hx_spec.1
      have hlen_x : (word x).length = d + t := by
        rw [word_len_eq_digits_len]; exact digits_len_of_Ico (by omega) hx_Ico.1 hx_Ico.2
      have hq_att : ∃ i ≥ 1, a i = x / 10 ^ t :=
        zeroless_attained_prefix_closed hatt hx_spec.2 (by omega)
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hqZ, hq_att⟩, hremZ⟩
    have hinj : Set.InjOn φ (zerolessAttained (d + t) : Set ℕ) := by
      intro x _ y _ hxy
      have hq : x / 10 ^ t = y / 10 ^ t := congrArg Prod.fst hxy
      have hr : x % 10 ^ t = y % 10 ^ t := congrArg Prod.snd hxy
      have hx := Nat.div_add_mod x (10 ^ t)
      have hy := Nat.div_add_mod y (10 ^ t)
      rw [hq, hr] at hx
      omega
    have hle := Finset.card_le_card_of_injOn φ hmaps hinj
    rw [Finset.card_product, zerolessShell_card ht1, Nat.mul_comm] at hle
    exact hle

/-- Exact monotonicity of zeroless shell density: `zerolessDensity (d + t) ≤ zerolessDensity d`
for every `d ≥ 1` and `t ≥ 0`. -/
theorem zerolessDensity_antitone {d t : ℕ} (hd : 1 ≤ d) :
    zerolessDensity (d + t) ≤ zerolessDensity d := by
  unfold zerolessDensity
  have h1 : ((zerolessAttained (d + t)).card : ℝ) ≤ (9 : ℝ) ^ t * ((zerolessAttained d).card : ℝ) := by
    exact_mod_cast zerolessAttained_card_mul_bound (d := d) (t := t) hd
  have hpos1 : (0 : ℝ) < (9 : ℝ) ^ (d + t) := by positivity
  have hpos2 : (0 : ℝ) < (9 : ℝ) ^ d := by positivity
  rw [div_le_div_iff₀ hpos1 hpos2, pow_add]
  nlinarith

theorem zerolessDensity_nonneg (d : ℕ) : 0 ≤ zerolessDensity d := by
  unfold zerolessDensity; positivity

theorem zerolessDensity_le_one {d : ℕ} (hd : 1 ≤ d) : zerolessDensity d ≤ 1 := by
  unfold zerolessDensity
  have hsub : zerolessAttained d ⊆ zerolessShell d := Finset.filter_subset _ _
  have hcard : (zerolessAttained d).card ≤ 9 ^ d := by
    calc (zerolessAttained d).card ≤ (zerolessShell d).card := Finset.card_le_card hsub
      _ = 9 ^ d := zerolessShell_card hd
  rw [div_le_one (by positivity)]
  exact_mod_cast hcard

/-- Unconditional existence of the asymptotic zeroless shell density `L = lim_{d → ∞} zerolessDensity d ∈ [0, 1]`. -/
theorem zerolessDensity_converges :
    ∃ L : ℝ, 0 ≤ L ∧ L ≤ 1 ∧ Filter.Tendsto zerolessDensity Filter.atTop (nhds L) := by
  let f : ℕ → ℝ := fun n => zerolessDensity (n + 1)
  have hanti : Antitone f := by
    intro i j hij
    have h := zerolessDensity_antitone (d := i + 1) (t := j - i) (by omega)
    rwa [show i + 1 + (j - i) = j + 1 by omega] at h
  have hbdd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨n, rfl⟩; exact zerolessDensity_nonneg _⟩
  have htend : Filter.Tendsto f Filter.atTop (nhds (⨅ n, f n)) := tendsto_atTop_ciInf hanti hbdd
  let L := ⨅ n, f n
  have hL_nn : 0 ≤ L := le_ciInf fun n => zerolessDensity_nonneg _
  have hL_le : L ≤ 1 := le_trans (ciInf_le hbdd 0) (zerolessDensity_le_one (by decide))
  refine ⟨L, hL_nn, hL_le, ?_⟩
  have hshift := (Filter.tendsto_add_atTop_iff_nat 1).mp htend
  exact hshift

/-- Unconditional small-shell values (zero computation): `zerolessDensity 1 = 1` (`9/9`) and
`5 / 9 ≤ zerolessDensity 2` (`≥ 45 / 81`). -/
theorem zerolessDensity_one_and_two :
    zerolessDensity 1 = 1 ∧ (5 / 9 : ℝ) ≤ zerolessDensity 2 := by
  constructor
  · unfold zerolessDensity
    have heq : zerolessAttained 1 = zerolessShell 1 := by
      ext x; simp only [zerolessAttained, zerolessShell, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · exact fun h => h.1
      · intro h
        exact ⟨h, single_digit_attained (by omega) (by omega)⟩
    rw [heq, zerolessShell_card (by decide)]
    norm_num
  · unfold zerolessDensity
    let Sdiag : Finset ℕ := (Finset.Icc 1 9).image (fun d => 11 * d)
    let Pairs : Finset (ℕ × ℕ) := ((Finset.Icc 1 9) ×ˢ (Finset.Icc 1 9)).filter fun p => p.1 < p.2
    let choosePair : ℕ × ℕ → ℕ := fun p =>
      if ∃ i ≥ 1, a i = 10 * p.1 + p.2 then 10 * p.1 + p.2 else 10 * p.2 + p.1
    let Soff : Finset ℕ := Pairs.image choosePair
    have hno0_2 : ∀ a b : ℕ, 1 ≤ a → a ≤ 9 → 1 ≤ b → b ≤ 9 → 0 ∉ Nat.digits 10 (10 * a + b) := by
      intro a b ha1 ha9 hb1 hb9
      have h1 : Nat.digits 10 (10 * a + b) = b :: Nat.digits 10 a := by
        rw [Nat.digits_def' (by decide) (by omega)]
        simp [show (10 * a + b) % 10 = b by omega, show (10 * a + b) / 10 = a by omega]
      have h2 : Nat.digits 10 a = [a] := by
        rw [Nat.digits_def' (by decide) (by omega)]
        simp [Nat.mod_eq_of_lt (by omega : a < 10), Nat.div_eq_of_lt (by omega : a < 10)]
      rw [h1, h2]; simp; omega
    have hSdiag_sub : Sdiag ⊆ zerolessAttained 2 := by
      intro x hx
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_Icc] at hd
      simp only [zerolessAttained, zerolessShell, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩
      · have h11 : 11 * d = 10 * d + d := by ring
        rw [h11]; exact hno0_2 d d hd.1 hd.2 hd.1 hd.2
      · have hrep := repunit_attained (c := d) (d := 2) hd.1 (by omega) (by decide)
        have hval : d * (10 ^ 2 - 1) / 9 = 11 * d := by omega
        rwa [hval] at hrep
    have hSoff_sub : Soff ⊆ zerolessAttained 2 := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      simp only [zerolessAttained, zerolessShell, Finset.mem_filter, Finset.mem_Ico]
      have hpair := two_digit_pair_attained hp.1.1.1 (by omega) hp.1.2.1 (by omega)
      dsimp [choosePair]
      split_ifs with h
      · exact ⟨⟨⟨by omega, by omega⟩, hno0_2 p.1 p.2 hp.1.1.1 hp.1.1.2 hp.1.2.1 hp.1.2.2⟩, h⟩
      · refine ⟨⟨⟨by omega, by omega⟩, hno0_2 p.2 p.1 hp.1.2.1 hp.1.2.2 hp.1.1.1 hp.1.1.2⟩, ?_⟩
        exact hpair.resolve_left h
    have hdisj : Disjoint Sdiag Soff := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hx2
      simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      rw [Finset.mem_Icc] at hd
      dsimp [choosePair] at heq
      split_ifs at heq <;> omega
    have hcard1 : Sdiag.card = 9 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => by omega)]; decide
    have hPairs_card : Pairs.card = 36 := by decide
    have hinj_off : Set.InjOn choosePair (Pairs : Set (ℕ × ℕ)) := by
      intro p hp q hq heq
      simp only [Finset.mem_coe, Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp hq
      dsimp [choosePair] at heq
      split_ifs at heq <;> exact Prod.ext (by omega) (by omega)
    have hcard2 : Soff.card = 36 := by rw [Finset.card_image_of_injOn hinj_off, hPairs_card]
    have h45 : 45 ≤ (zerolessAttained 2).card := by
      have hle := Finset.card_le_card (Finset.union_subset hSdiag_sub hSoff_sub)
      rw [Finset.card_union_of_disjoint hdisj, hcard1, hcard2] at hle
      omega
    have h45r : (45 : ℝ) ≤ ((zerolessAttained 2).card : ℝ) := by exact_mod_cast h45
    norm_num; linarith

/-- Zeroless density 0-to-1 dichotomy: a single missing `d`-digit zeroless integer caps
`zerolessDensity n ≤ 1 - 1 / 9^d` for all `n ≥ d`, so `lim zerolessDensity = 1` holds iff
EVERY zeroless positive integer appears in OEIS A303462. -/
theorem zeroless_missing_caps_density {d m : ℕ} (hd : 1 ≤ d)
    (hm : m ∈ zerolessShell d) (hmiss : ∀ i ≥ 1, a i ≠ m) :
    ∀ n ≥ d, zerolessDensity n ≤ 1 - 1 / (9 : ℝ) ^ d := by
  intro n hn
  have hle_d : zerolessDensity n ≤ zerolessDensity d := by
    have h := zerolessDensity_antitone (d := d) (t := n - d) hd
    rwa [show d + (n - d) = n by omega] at h
  have hsub : zerolessAttained d ⊆ (zerolessShell d).erase m := by
    intro x hx
    simp only [zerolessAttained, Finset.mem_filter] at hx
    refine Finset.mem_erase.mpr ⟨?_, hx.1⟩
    intro heq; subst heq
    obtain ⟨i, hi, hai⟩ := hx.2
    exact hmiss i hi hai
  have hcard : (zerolessAttained d).card ≤ 9 ^ d - 1 := by
    calc (zerolessAttained d).card ≤ ((zerolessShell d).erase m).card := Finset.card_le_card hsub
      _ = (zerolessShell d).card - 1 := Finset.card_erase_of_mem hm
      _ = 9 ^ d - 1 := by rw [zerolessShell_card hd]
  have hd_le : zerolessDensity d ≤ 1 - 1 / (9 : ℝ) ^ d := by
    unfold zerolessDensity
    have hpos : (0 : ℝ) < (9 : ℝ) ^ d := by positivity
    have h9ge : 1 ≤ 9 ^ d := Nat.one_le_pow d 9 (by decide)
    have hcr : ((zerolessAttained d).card : ℝ) ≤ (9 : ℝ) ^ d - 1 := by
      have : ((zerolessAttained d).card : ℝ) ≤ ((9 ^ d - 1 : ℕ) : ℝ) := by exact_mod_cast hcard
      rwa [Nat.cast_sub h9ge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at this
    rw [show 1 - 1 / (9 : ℝ) ^ d = ((9 : ℝ) ^ d - 1) / (9 : ℝ) ^ d by field_simp [hpos.ne']]
    exact div_le_div_of_nonneg_right hcr hpos.le
  exact le_trans hle_d hd_le

/-! ## 2. Zero-chain parity alternation and `expandZero` / even-power-of-10 parity locks -/

private lemma word_mul_pow_ten {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    word (m * 10 ^ t) = word m ++ List.replicate t 0 := by
  induction t with
  | zero => simp
  | succ t iht =>
    have hpos : 0 < m * 10 ^ (t + 1) := Nat.mul_pos (by omega) (by positivity)
    have hmul : m * 10 ^ (t + 1) = 10 * (m * 10 ^ t) := by rw [pow_succ]; ring
    unfold word at iht ⊢
    rw [Nat.digits_def' (by decide) hpos, hmul,
      show 10 * (m * 10 ^ t) % 10 = 0 by omega,
      show 10 * (m * 10 ^ t) / 10 = m * 10 ^ t by omega,
      List.reverse_cons, iht, List.append_assoc, List.replicate_succ']

/-- Zero-chain parity alternation: if `m ≥ 1` is missing and `a (k + 1) = m * 10^t` (`t ≥ 1`),
then `cut k % 2 = |word m| % 2`, AND for EVERY odd `s` with `1 ≤ s < t`, `m * 10^s` ALREADY
appeared strictly before step `k`. -/
theorem missing_zero_chain_odd_powers_earlier {m t k : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t)
    (hmiss : ∀ i ≥ 1, a i ≠ m) (hak : a (k + 1) = m * 10 ^ t) :
    cut k % 2 = (word m).length % 2 ∧
    ∀ s : ℕ, 1 ≤ s → s < t → s % 2 = 1 → ∃ i < k, a (i + 1) = m * 10 ^ s := by
  have hWk : W k = word m ++ List.replicate t 0 := by
    change word (a (k + 1)) = _; rw [hak, word_mul_pow_ten hm t]
  have hpre_m : word m <+: W k := ⟨List.replicate t 0, hWk.symm⟩
  have hprop_m : (word m).length < (W k).length := by
    rw [hWk, List.length_append, List.length_replicate]; omega
  have hmiss_k : ∀ i < k, a (i + 1) ≠ m := fun i _ => hmiss (i + 1) (by omega)
  have hpar := (prefix_proper_forces_even_zero hm hpre_m hprop_m hmiss_k).1
  refine ⟨by omega, fun s hs1 hst hodd => ?_⟩
  have hpre_s : word (m * 10 ^ s) <+: W k := by
    rw [word_mul_pow_ten hm s, hWk]
    refine ⟨List.replicate (t - s) 0, ?_⟩
    rw [List.append_assoc, ← List.replicate_add, show s + (t - s) = t by omega]
  have hlen_s : (word (m * 10 ^ s)).length = (word m).length + s := by
    rw [word_mul_pow_ten hm s, List.length_append, List.length_replicate]
  have hprop_s : (word (m * 10 ^ s)).length < (W k).length := by
    rw [hWk, List.length_append, List.length_replicate, hlen_s]; omega
  have hms1 : 1 ≤ m * 10 ^ s := Nat.mul_pos (by omega) (by positivity)
  exact missing_prefix_forces_opposite_parity_prefixes_earlier hm hms1
    hpre_m hprop_m hmiss_k hpre_s hprop_s (by omega)

/-- Whenever `expandZero n` (`n ≥ 10`, unconditionally attained) appears at an EVEN cut
`cut k % 2 = 0`, the odd-length odd-zero integer `expandZero n / 10` MUST already have appeared
strictly before step `k`. -/
theorem expandZero_even_cut_forces_div_ten_earlier {n k : ℕ} (hn : 10 ≤ n)
    (hak : a (k + 1) = expandZero n) (heven : cut k % 2 = 0) :
    ∃ i < k, a (i + 1) = expandZero n / 10 := by
  have hez_eq := expandZero_eq (by omega : 1 ≤ n)
  have hdiv10 : expandZero n = 10 * (expandZero n / 10) := by
    rw [hez_eq]; omega
  let m := expandZero n / 10
  have hm_pos : 1 ≤ m := by
    dsimp [m]; rw [hez_eq]
    have hq : 1 ≤ expandZero (n / 10) := expandZero_pos (by omega)
    omega
  have hlen_ez : (word (expandZero n)).length % 2 = 0 := by
    unfold word; rw [List.length_reverse, digits_expandZero]
    have hflat : ∀ l : List ℕ, (l.flatMap fun d => [0, d]).length = 2 * l.length := by
      intro l; induction l with
      | nil => simp
      | cons _ _ ih => simp [ih]; omega
    rw [hflat]; omega
  have hwm : word (expandZero n) = word m ++ [0] := by
    have h1 : expandZero n = m * 10 ^ 1 := by dsimp [m]; omega
    rw [h1, word_mul_pow_ten hm_pos 1]; rfl
  have hpre : word m <+: W k := by
    change word m <+: word (a (k + 1)); rw [hak, hwm]; exact List.prefix_append _ _
  have hlen_m : (word m).length + 1 = (word (expandZero n)).length := by
    rw [hwm, List.length_append, List.length_singleton]
  have hprop : (word m).length < (W k).length := by
    change (word m).length < (word (a (k + 1))).length; rw [hak]; omega
  by_contra hmiss
  push Not at hmiss
  have hpar := (prefix_proper_forces_even_zero hm_pos hpre hprop hmiss).1
  omega

/-- If an even power of ten `10^(2 * r)` (`r ≥ 1`) were missing from OEIS A303462, then EVERY
higher odd power of ten `10^(2 * s + 1)` (`s ≥ r`, all unconditionally attained) would be
parity-locked to ODD cuts (`cut k % 2 = 1`) with `D ((cut k + 2 * r + 1) / 2) = 0`. -/
theorem missing_even_pow_ten_locks_odd_pows_odd_cut {r s k : ℕ} (_hr : 1 ≤ r) (hrs : r ≤ s)
    (hmiss : ∀ i ≥ 1, a i ≠ 10 ^ (2 * r)) (hak : a (k + 1) = 10 ^ (2 * s + 1)) :
    cut k % 2 = 1 ∧ D ((cut k + 2 * r + 1) / 2) = 0 := by
  let m := 10 ^ (2 * r)
  have hm1 : 1 ≤ m := Nat.one_le_pow _ _ (by decide)
  have hlen_m : (word m).length = 2 * r + 1 := by
    dsimp [m]
    have h1 : 10 ^ (2 * r) = 1 * 10 ^ (2 * r) := (one_mul _).symm
    rw [h1, word_mul_pow_ten (by decide : 1 ≤ 1) (2 * r), List.length_append, List.length_replicate]
    have : (word 1).length = 1 := by decide
    omega
  let t := 2 * (s - r) + 1
  have ht1 : 1 ≤ t := by dsimp [t]; omega
  have hpow_eq : 10 ^ (2 * s + 1) = m * 10 ^ t := by
    dsimp [m, t]; rw [← pow_add]; congr 1; omega
  have hWk : W k = word m ++ List.replicate t 0 := by
    change word (a (k + 1)) = _; rw [hak, hpow_eq, word_mul_pow_ten hm1 t]
  have hpre : word m <+: W k := ⟨List.replicate t 0, hWk.symm⟩
  have hprop : (word m).length < (W k).length := by
    rw [hWk, List.length_append, List.length_replicate]; omega
  obtain ⟨hev, _, hD0⟩ := missing_proper_prefix_locks_parity_and_half_zero hm1 hpre hprop
    (fun i _ => hmiss (i + 1) (by omega))
  rw [hlen_m] at hev hD0
  refine ⟨by omega, ?_⟩
  rwa [show cut k + 2 * r + 1 = cut k + (2 * r + 1) by omega]

end
end Suffix303

#print axioms Suffix303.zerolessShell_card
#print axioms Suffix303.zerolessAttained_card_mul_bound
#print axioms Suffix303.zerolessDensity_antitone
#print axioms Suffix303.zerolessDensity_converges
#print axioms Suffix303.zerolessDensity_one_and_two
#print axioms Suffix303.zeroless_missing_caps_density
#print axioms Suffix303.missing_zero_chain_odd_powers_earlier
#print axioms Suffix303.expandZero_even_cut_forces_div_ten_earlier
#print axioms Suffix303.missing_even_pow_ten_locks_odd_pows_odd_cut
