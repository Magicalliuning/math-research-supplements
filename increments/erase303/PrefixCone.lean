import ResidueDense
import ArrivalParity
/-!
# Benford Prefix-Cone Exclusion, Hereditary Prefix Closure, and 0-to-1 Density Dichotomy

Proves that any proper decimal prefix of a term `a (k + 1)` followed by a nonzero digit must
already have appeared strictly earlier in OEIS A303462, with sharp consequences for shell density,
natural density, residue-class density, and the exact equivalence between prefix coverage and
surjectivity:

* `prefix_proper_forces_even_zero`: if `word m <+: W k` with `(word m).length < (W k).length` and
  `m` has not appeared before step `k`, then `(cut k + (word m).length) % 2 = 0` and the digit
  immediately following `word m` in `W k` must be `0`.
* `prefix_nonzero_forces_earlier`: if `word m ++ [c] <+: W k` with `1 ≤ c < 10`, then
  `∃ i < k, a (i + 1) = m`.
* `nonzero_digit_prefix_earlier`: for every `k` and every `1 ≤ j < (W k).length` with
  `(W k).getD j 0 ≠ 0`, the prefix integer `a (k + 1) / 10 ^ ((W k).length - j)` appeared strictly
  earlier (`∃ i < k`).
* `missing_kills_prefix_cone`: if `m ≥ 1` never appears in `a`, then for every `t ≥ 1` every
  integer in the Benford cone `[(10 * m + 1) * 10^(t - 1), (10 * m + 10) * 10^(t - 1))` never
  appears in `a`.
* `missing_shell_card_upper_bound`: a single missing `d`-digit integer removes at least
  `9 * 10^(n - d - 1)` integers (density `10^(-d)`) from every decimal shell `[10^(n - 1), 10^n)`
  (`n ≥ d + 1`).
* `missing_interval_density_drop`: a single missing `d`-digit integer forces the attained count in
  `[1, N]` to be `≤ (1 - 9 / 10^(d + 2)) * N` for all `N ≥ 10^(d + 1)`.
* `shell_upper_density_one_iff_surjective`: `limsup_{n → ∞} |A(n)| / (9 * 10^(n - 1)) = 1` is
  equivalent to surjectivity of OEIS A303462.
* `upper_natural_density_one_iff_surjective`: upper natural density `1` of `range(a)` is
  equivalent to surjectivity of OEIS A303462.
* `prefix_coverage_iff_surjective`: every `m ≥ 1` appearing as a nonzero-followed decimal prefix
  of at least one term is equivalent to surjectivity of OEIS A303462.
* `missing_residue_shell_drop`: a single missing `d`-digit integer carves a `10^(-d)` hole out of
  every residue class `r (mod 10^s)` in every decimal shell `[10^(n - 1), 10^n)` (`n ≥ d + 1 + s`).
* `prefix_no_two_consecutive_missing`: for every `k` and `1 ≤ j` with `j + 1 < (W k).length`, at
  least one of the two consecutive proper prefixes `a (k + 1) / 10 ^ ((W k).length - j)` and
  `a (k + 1) / 10 ^ ((W k).length - (j + 1))` appeared strictly earlier (`∃ i < k`).
* `at_least_half_prefixes_earlier`: for every `k`, at least `((W k).length - 1) / 2` proper decimal
  prefixes of `a (k + 1)` already appeared strictly earlier in `terms k`.
* `missing_pair_kills_full_benford_cone`: if neither `m` nor `10 * m` ever appears in `a`, then
  for every `t ≥ 2`, NO integer in the entire Benford interval `[m * 10^t, (m + 1) * 10^t)` ever
  appears in `a`.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

/-- Number of attained `n`-digit positive integers (`10^(n-1) ≤ x < 10^n`) in OEIS A303462. -/
def shellAttained (n : ℕ) : Finset ℕ :=
  (Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter fun x => ∃ i : ℕ, 1 ≤ i ∧ a i = x

/-- Number of attained positive integers in `[1, N]` in OEIS A303462. -/
def intervalAttained (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun x => ∃ i : ℕ, 1 ≤ i ∧ a i = x

private lemma word_len_lt_implies_lt {m x : ℕ} (hm : 1 ≤ m) (hx : 1 ≤ x)
    (hlen : (word m).length < (word x).length) : m < x := by
  have hm_ne : m ≠ 0 := by omega
  have hx_ne : x ≠ 0 := by omega
  have hml : (word m).length = (Nat.digits 10 m).length := by unfold word; rw [List.length_reverse]
  have hxl : (word x).length = (Nat.digits 10 x).length := by unfold word; rw [List.length_reverse]
  have h1 : m < 10 ^ (Nat.digits 10 m).length := Nat.lt_base_pow_length_digits (by decide : 1 < 10)
  have hlog := Nat.length_digits 10 x (by decide) hx_ne
  have h2 : 10 ^ (Nat.digits 10 m).length ≤ 10 ^ Nat.log 10 x :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 10 ^ Nat.log 10 x ≤ x := Nat.pow_log_le_self 10 hx_ne
  omega

private lemma selfSimilar_of_prefix {u v : List ℕ} (hpre : u <+: v) (hv : SelfSimilar v) :
    SelfSimilar u := by
  obtain ⟨w, rfl⟩ := hpre
  intro i hi
  have h := hv i (by rw [List.length_append]; omega)
  rw [List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ (by omega)] at h
  exact h

/-- Sharp proper-prefix obstruction: if `word m` is a proper prefix of `W k` and `m` has not
appeared before step `k`, then `(cut k + |word m|) % 2 = 0` and the next digit of `W k` is `0`. -/
theorem prefix_proper_forces_even_zero {m k : ℕ} (hm : 1 ≤ m)
    (hpre : word m <+: W k) (hproper : (word m).length < (W k).length)
    (hmiss : ∀ i < k, a (i + 1) ≠ m) :
    (cut k + (word m).length) % 2 = 0 ∧ (W k).getD (word m).length 0 = 0 := by
  have hlt : m < a (k + 1) := word_len_lt_implies_lt hm (step k).1.1 hproper
  have hstep_ss : SelfSimilar (stream k ++ W k) := (step k).1.2.2.1
  have hpre_full : stream k ++ word m <+: stream k ++ W k := by
    obtain ⟨t, ht⟩ := hpre
    exact ⟨t, by rw [← ht, List.append_assoc]⟩
  have hss : SelfSimilar (stream k ++ word m) := selfSimilar_of_prefix hpre_full hstep_ss
  have hnot_fits : ¬ Fits (stream k) m := by
    intro hfits
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (earlier hm hfits hlt)
    have hi_lt : i < k := by rwa [terms_length] at hi
    have ha_eq : a (i + 1) = m := by
      have eq := terms_getD_eq_a (n := i + 1) (N := k) (by omega) hi_lt
      rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi, he] at eq
      exact eq.symm
    exact hmiss i hi_lt ha_eq
  have hnext0 : Erasure.next (stream k ++ word m) = 0 := by
    by_contra hne
    exact hnot_fits ⟨hss, hne⟩
  unfold Erasure.next at hnext0
  by_cases hev : 0 < (stream k ++ word m).length ∧ (stream k ++ word m).length % 2 = 0
  · rw [if_pos hev] at hnext0
    have hlen_eq : (stream k ++ word m).length = cut k + (word m).length := by
      rw [List.length_append]; rfl
    have heven : (cut k + (word m).length) % 2 = 0 := by omega
    refine ⟨heven, ?_⟩
    let u := (stream k ++ word m).length / 2
    have h2u : 2 * u = cut k + (word m).length := by omega
    have h2u_lt : 2 * u < (stream k ++ W k).length := by
      rw [List.length_append]; change 2 * u < cut k + (W k).length; omega
    have hss_u := hstep_ss u h2u_lt
    have hleft : (stream k ++ W k).getD (2 * u) 0 = (W k).getD (word m).length 0 := by
      rw [List.getD_append_right _ _ _ _ (by change cut k ≤ 2 * u; omega)]
      congr 1; change 2 * u - cut k = (word m).length; omega
    have hu_lt : u < (stream k ++ word m).length := by omega
    obtain ⟨tail, htail⟩ := hpre
    have hright : (stream k ++ W k).getD u 0 = (stream k ++ word m).getD u 0 := by
      have hfull : stream k ++ W k = (stream k ++ word m) ++ tail := by
        rw [← htail, List.append_assoc]
      rw [hfull, List.getD_append _ _ _ _ hu_lt]
    rw [hleft, hright] at hss_u
    exact hss_u.trans hnext0
  · rw [if_neg hev] at hnext0
    omega

/-- Nonzero-followed prefix theorem: if `word m ++ [c]` is a prefix of `W k` with `c ≠ 0`, then
`m` MUST have already appeared strictly earlier at some step `i < k`. -/
theorem prefix_nonzero_forces_earlier {m c k : ℕ} (hm : 1 ≤ m) (hc : c ≠ 0)
    (hpre : word m ++ [c] <+: W k) :
    ∃ i < k, a (i + 1) = m := by
  by_contra hmiss
  push Not at hmiss
  obtain ⟨tail, htail⟩ := hpre
  have hpre_m : word m <+: W k := ⟨c :: tail, by simpa [List.append_assoc] using htail⟩
  have hproper : (word m).length < (W k).length := by
    have := congrArg List.length htail
    simp at this; omega
  have hzero := (prefix_proper_forces_even_zero hm hpre_m hproper hmiss).2
  have hc_eq : (W k).getD (word m).length 0 = c := by
    rw [← htail, List.append_assoc, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
    simp
  exact hc (hc_eq.symm.trans hzero)

private lemma word_div_pow : ∀ s x : ℕ, s ≤ (word x).length →
    word (x / 10 ^ s) = (word x).take ((word x).length - s)
  | 0, x, _ => by simp
  | s + 1, x, hs => by
    have hx_pos : 0 < x := by
      by_contra h0
      have hx0 : x = 0 := by omega
      subst hx0; simp [word] at hs
    have hdef : Nat.digits 10 x = (x % 10) :: Nat.digits 10 (x / 10) :=
      Nat.digits_def' (by decide : 1 < 10) hx_pos
    have hwx : word x = word (x / 10) ++ [x % 10] := by
      unfold word; rw [hdef, List.reverse_cons]
    have hlen : (word x).length = (word (x / 10)).length + 1 := by
      rw [hwx, List.length_append, List.length_singleton]
    have hs' : s ≤ (word (x / 10)).length := by omega
    have hdiv : x / 10 ^ (s + 1) = (x / 10) / 10 ^ s := by
      rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [hdiv, word_div_pow s (x / 10) hs', hwx]
    have hsub : (word (x / 10) ++ [x % 10]).length - (s + 1) = (word (x / 10)).length - s := by
      rw [List.length_append, List.length_singleton]; omega
    rw [hsub, List.take_append_of_le_length (by omega)]

/-- Hereditary prefix closure: every nonzero digit after index `0` in `a (k + 1)` splits off a
proper decimal prefix `a (k + 1) / 10 ^ ((W k).length - j)` that appeared strictly earlier. -/
theorem nonzero_digit_prefix_earlier {k j : ℕ} (hj1 : 1 ≤ j) (hjl : j < (W k).length)
    (hnz : (W k).getD j 0 ≠ 0) :
    ∃ i < k, a (i + 1) = a (k + 1) / 10 ^ ((W k).length - j) := by
  let s := (W k).length - j
  let m := a (k + 1) / 10 ^ s
  have hwm : word m = (W k).take j := by
    have h := word_div_pow s (a (k + 1)) (by change s ≤ (W k).length; omega)
    have hsub : (word (a (k + 1))).length - s = j := by change (W k).length - s = j; omega
    rw [hsub] at h
    exact h
  have hm_pos : 1 ≤ m := by
    cases hm0 : m with
    | zero =>
      have hlen : (word m).length = j := by rw [hwm, List.length_take]; omega
      rw [hm0] at hlen; simp [word] at hlen; omega
    | succ _ => omega
  have htake_succ : (W k).take (j + 1) = word m ++ [(W k).getD j 0] := by
    rw [List.take_add_one, hwm, List.getElem?_eq_getElem hjl, Option.toList_some,
      List.getD_eq_getElem _ _ hjl]
  have hpre : word m ++ [(W k).getD j 0] <+: W k := by
    rw [← htake_succ]; exact List.take_prefix (j + 1) (W k)
  exact prefix_nonzero_forces_earlier hm_pos hnz hpre

private lemma benford_cone_has_nonzero_prefix : ∀ r m x : ℕ, 1 ≤ m →
    (10 * m + 1) * 10 ^ r ≤ x → x < (10 * m + 10) * 10 ^ r →
    ∃ c : ℕ, 1 ≤ c ∧ c < 10 ∧ word m ++ [c] <+: word x
  | 0, m, x, hm, hlo, hhi => by
    simp only [pow_zero, mul_one] at hlo hhi
    let c := x - 10 * m
    have hc1 : 1 ≤ c := by omega
    have hc9 : c < 10 := by omega
    have hx_eq : x = 10 * m + c := by omega
    have hx_pos : 0 < x := by omega
    have hdef : Nat.digits 10 x = (x % 10) :: Nat.digits 10 (x / 10) :=
      Nat.digits_def' (by decide : 1 < 10) hx_pos
    have hmod : x % 10 = c := by omega
    have hdiv : x / 10 = m := by omega
    refine ⟨c, hc1, hc9, ?_⟩
    have hwx : word x = word m ++ [c] := by
      unfold word; rw [hdef, hmod, hdiv, List.reverse_cons]
    rw [hwx]
  | r + 1, m, x, hm, hlo, hhi => by
    have hlo' : (10 * m + 1) * 10 ^ r ≤ x / 10 := by
      rw [pow_succ, ← mul_assoc] at hlo
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr hlo
    have hhi' : x / 10 < (10 * m + 10) * 10 ^ r := by
      rw [pow_succ, ← mul_assoc] at hhi
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr hhi
    obtain ⟨c, hc1, hc9, hpre⟩ := benford_cone_has_nonzero_prefix r m (x / 10) hm hlo' hhi'
    have hx_pos : 0 < x := by
      have h1 : 0 < 10 ^ (r + 1) := by positivity
      have h2 : 0 < (10 * m + 1) * 10 ^ (r + 1) := Nat.mul_pos (by omega) h1
      omega
    have hwx : word x = word (x / 10) ++ [x % 10] := by
      unfold word
      rw [Nat.digits_def' (by decide : 1 < 10) hx_pos, List.reverse_cons]
    refine ⟨c, hc1, hc9, ?_⟩
    rw [hwx]
    exact hpre.trans (List.prefix_append _ _)

/-- Benford prefix-cone exclusion: if `m ≥ 1` never appears in OEIS A303462, then for every
`t ≥ 1` NO integer `x ∈ [(10 * m + 1) * 10^(t - 1), (10 * m + 10) * 10^(t - 1))` ever appears. -/
theorem missing_kills_prefix_cone {m : ℕ} (hm : 1 ≤ m) (hmiss : ∀ i ≥ 1, a i ≠ m)
    {t x : ℕ} (_ht : 1 ≤ t)
    (hlo : (10 * m + 1) * 10 ^ (t - 1) ≤ x) (hhi : x < (10 * m + 10) * 10 ^ (t - 1)) :
    ∀ i ≥ 1, a i ≠ x := by
  intro i hi hax
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  obtain ⟨c, hc1, _, hpre⟩ := benford_cone_has_nonzero_prefix (t - 1) m x hm hlo hhi
  have hpre_k : word m ++ [c] <+: W k := by simpa only [W, hax] using hpre
  obtain ⟨j, _, haj⟩ := prefix_nonzero_forces_earlier hm (by omega) hpre_k
  exact hmiss (j + 1) (by omega) haj

/-- Shell density drop: if `m ≥ 1` of decimal length `d` never appears in `a`, then for every
`n ≥ d + 1`, the `n`-digit shell misses at least `9 * 10 ^ (n - d - 1)` integers. -/
theorem missing_shell_card_upper_bound {m : ℕ} (hm : 1 ≤ m) (hmiss : ∀ i ≥ 1, a i ≠ m)
    {n : ℕ} (hn : (word m).length + 1 ≤ n) :
    (shellAttained n).card + 9 * 10 ^ (n - (word m).length - 1) ≤ 9 * 10 ^ (n - 1) := by
  let d := (word m).length
  have hm_ne : m ≠ 0 := by omega
  have hd_eq : d = (Nat.digits 10 m).length := by unfold d word; rw [List.length_reverse]
  have hd : 1 ≤ d := by rw [hd_eq]; exact List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hm_ne)
  have hm_lo : 10 ^ (d - 1) ≤ m := by
    have hlog := Nat.length_digits 10 m (by decide) hm_ne
    have hlg : Nat.log 10 m = d - 1 := by omega
    rw [← hlg]; exact Nat.pow_log_le_self 10 hm_ne
  have hm_hi : m < 10 ^ d := by rw [hd_eq]; exact Nat.lt_base_pow_length_digits (by decide : 1 < 10)
  let r := n - d - 1
  let shell := Finset.Ico (10 ^ (n - 1)) (10 ^ n)
  let cone := Finset.Ico ((10 * m + 1) * 10 ^ r) ((10 * m + 10) * 10 ^ r)
  have hcone_sub : cone ⊆ shell := by
    intro x hx
    rw [Finset.mem_Ico] at hx ⊢
    have hpow_lo : 10 ^ (n - 1) = 10 ^ d * 10 ^ r := by rw [← pow_add]; congr 1; omega
    have hpow_hi : 10 ^ n = 10 ^ (d + 1) * 10 ^ r := by rw [← pow_add]; congr 1; omega
    have h10_lo : 10 ^ d ≤ 10 * m + 1 := by
      have : 10 ^ d = 10 * 10 ^ (d - 1) := by rw [← pow_succ']; congr 1; omega
      omega
    have h10_hi : 10 * m + 10 ≤ 10 ^ (d + 1) := by rw [pow_succ']; omega
    have hlo' : 10 ^ (n - 1) ≤ (10 * m + 1) * 10 ^ r := by
      rw [hpow_lo]; exact Nat.mul_le_mul_right _ h10_lo
    have hhi' : (10 * m + 10) * 10 ^ r ≤ 10 ^ n := by
      rw [hpow_hi]; exact Nat.mul_le_mul_right _ h10_hi
    omega
  have hdisj : Disjoint (shellAttained n) cone := by
    rw [Finset.disjoint_left]
    intro x hxA hxC
    rw [shellAttained, Finset.mem_filter] at hxA
    rw [Finset.mem_Ico] at hxC
    obtain ⟨i, hi, hai⟩ := hxA.2
    exact missing_kills_prefix_cone hm hmiss (t := r + 1) (by omega)
      (by simpa using hxC.1) (by simpa using hxC.2) i hi hai
  have hsum_le : (shellAttained n).card + cone.card ≤ shell.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) hcone_sub)
  have hcone_card : cone.card = 9 * 10 ^ r := by
    rw [Nat.card_Ico]
    have : (10 * m + 10) * 10 ^ r - (10 * m + 1) * 10 ^ r =
        ((10 * m + 10) - (10 * m + 1)) * 10 ^ r := (Nat.sub_mul _ _ _).symm
    rw [this]; congr 1; omega
  have hshell_card : shell.card = 9 * 10 ^ (n - 1) := by
    rw [Nat.card_Ico]
    have : 10 ^ n = 10 * 10 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  rw [hcone_card, hshell_card] at hsum_le
  exact hsum_le

/-- Natural-density drop: if `m ≥ 1` of decimal length `d` never appears in `a`, then for every
`N ≥ 10 ^ (d + 1)`, at least `9 / 10 ^ (d + 2)` of `[1, N]` is missing from `a`. -/
theorem missing_interval_density_drop {m : ℕ} (hm : 1 ≤ m) (hmiss : ∀ i ≥ 1, a i ≠ m)
    {N : ℕ} (hN : 10 ^ ((word m).length + 1) ≤ N) :
    ((intervalAttained N).card : ℝ) ≤ (1 - 9 / (10 : ℝ) ^ ((word m).length + 2)) * (N : ℝ) := by
  let d := (word m).length
  have hpow_d1 : 0 < 10 ^ (d + 1) := by positivity
  have hN_pos : 0 < N := lt_of_lt_of_le hpow_d1 hN
  let k := Nat.log 10 N
  have hk_ge : d + 1 ≤ k := Nat.le_log_of_pow_le (by decide) hN
  have hk_lo : 10 ^ k ≤ N := Nat.pow_log_le_self 10 (by omega)
  have hk_hi : N < 10 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) N
  let r := k - d - 1
  let cone := Finset.Ico ((10 * m + 1) * 10 ^ r) ((10 * m + 10) * 10 ^ r)
  have hm_ne : m ≠ 0 := by omega
  have hd_eq : d = (Nat.digits 10 m).length := by unfold d word; rw [List.length_reverse]
  have hm_hi : m < 10 ^ d := by rw [hd_eq]; exact Nat.lt_base_pow_length_digits (by decide : 1 < 10)
  have hcone_sub : cone ⊆ Finset.Icc 1 N := by
    intro x hx
    rw [Finset.mem_Ico] at hx
    rw [Finset.mem_Icc]
    have hpow_hi : 10 ^ k = 10 ^ (d + 1) * 10 ^ r := by rw [← pow_add]; congr 1; omega
    have h10_hi : 10 * m + 10 ≤ 10 ^ (d + 1) := by rw [pow_succ']; omega
    have hhi' : (10 * m + 10) * 10 ^ r ≤ 10 ^ k := by
      rw [hpow_hi]; exact Nat.mul_le_mul_right _ h10_hi
    have hpow_r_pos : 0 < 10 ^ r := by positivity
    have hpos_lo : 1 ≤ (10 * m + 1) * 10 ^ r := Nat.mul_pos (by omega) hpow_r_pos
    omega
  have hdisj : Disjoint (intervalAttained N) cone := by
    rw [Finset.disjoint_left]
    intro x hxA hxC
    rw [intervalAttained, Finset.mem_filter] at hxA
    rw [Finset.mem_Ico] at hxC
    obtain ⟨i, hi, hai⟩ := hxA.2
    exact missing_kills_prefix_cone hm hmiss (t := r + 1) (by omega)
      (by simpa using hxC.1) (by simpa using hxC.2) i hi hai
  have hsum_le : (intervalAttained N).card + cone.card ≤ N := by
    have h1 : (intervalAttained N).card + cone.card ≤ (Finset.Icc 1 N).card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) hcone_sub)
    simpa [Nat.card_Icc] using h1
  have hcone_card : cone.card = 9 * 10 ^ r := by
    rw [Nat.card_Ico]
    have : (10 * m + 10) * 10 ^ r - (10 * m + 1) * 10 ^ r =
        ((10 * m + 10) - (10 * m + 1)) * 10 ^ r := (Nat.sub_mul _ _ _).symm
    rw [this]; congr 1; omega
  rw [hcone_card] at hsum_le
  have hpow_N : (N : ℝ) ≤ (10 : ℝ) ^ (d + 2) * (10 : ℝ) ^ r := by
    have hnat : N ≤ 10 ^ (k + 1) := le_of_lt hk_hi
    have hmul : 10 ^ (k + 1) = 10 ^ (d + 2) * 10 ^ r := by rw [← pow_add]; congr 1; omega
    rw [hmul] at hnat
    exact_mod_cast hnat
  have hpos_den : (0 : ℝ) < (10 : ℝ) ^ (d + 2) := by positivity
  have hcone_ge : 9 / (10 : ℝ) ^ (d + 2) * (N : ℝ) ≤ (9 * 10 ^ r : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos_den]
    nlinarith
  have hsum_real : ((intervalAttained N).card : ℝ) + (9 * 10 ^ r : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hsum_le
  nlinarith

/-- Zero-to-one decimal-shell density dichotomy: OEIS A303462 is surjective if and only if
`limsup_{n → ∞} |A(n)| / (9 * 10^(n - 1)) = 1`. -/
theorem shell_upper_density_one_iff_surjective :
    (∀ m ≥ 1, ∃ i ≥ 1, a i = m) ↔
      ∀ ε : ℝ, 0 < ε → ∀ n₀ : ℕ, ∃ n ≥ n₀,
        (1 - ε) * (9 * (10 : ℝ) ^ (n - 1)) < ((shellAttained n).card : ℝ) := by
  constructor
  · intro hsurj ε hε n₀
    refine ⟨max n₀ 1, le_max_left _ _, ?_⟩
    let n := max n₀ 1
    have hn1 : 1 ≤ n := le_max_right _ _
    have hfull : shellAttained n = Finset.Ico (10 ^ (n - 1)) (10 ^ n) := by
      ext x; simp only [shellAttained, Finset.mem_filter, and_iff_left_iff_imp]
      intro hx
      rw [Finset.mem_Ico] at hx
      have hx1 : 1 ≤ x := le_trans (Nat.one_le_pow _ _ (by decide)) hx.1
      exact hsurj x hx1
    have hcard : (shellAttained n).card = 9 * 10 ^ (n - 1) := by
      rw [hfull, Nat.card_Ico]
      have : 10 ^ n = 10 * 10 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
      omega
    rw [hcard]
    push_cast
    have hpos : (0 : ℝ) < 9 * (10 : ℝ) ^ (n - 1) := by positivity
    nlinarith
  · intro hlim m hm
    by_contra hmiss
    push Not at hmiss
    let d := (word m).length
    have hε : (0 : ℝ) < 1 / (10 : ℝ) ^ d := by positivity
    obtain ⟨n, hn, hgt⟩ := hlim (1 / (10 : ℝ) ^ d) hε (d + 1)
    have hdrop := missing_shell_card_upper_bound hm hmiss hn
    have hdropR : ((shellAttained n).card : ℝ) + 9 * (10 : ℝ) ^ (n - d - 1) ≤
        9 * (10 : ℝ) ^ (n - 1) := by exact_mod_cast hdrop
    have hpow : (10 : ℝ) ^ (n - 1) = (10 : ℝ) ^ d * (10 : ℝ) ^ (n - d - 1) := by
      rw [← pow_add]; congr 1; omega
    have hmul : (1 / (10 : ℝ) ^ d) * (9 * (10 : ℝ) ^ (n - 1)) = 9 * (10 : ℝ) ^ (n - d - 1) := by
      rw [hpow]; field_simp
    nlinarith

/-- Zero-to-one natural-density dichotomy: OEIS A303462 is surjective if and only if
the range of `a` has upper natural density `1`. -/
theorem upper_natural_density_one_iff_surjective :
    (∀ m ≥ 1, ∃ i ≥ 1, a i = m) ↔
      ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ N ≥ N₀,
        (1 - ε) * (N : ℝ) < ((intervalAttained N).card : ℝ) := by
  constructor
  · intro hsurj ε hε N₀
    refine ⟨max N₀ 1, le_max_left _ _, ?_⟩
    let N := max N₀ 1
    have hN1 : 1 ≤ N := le_max_right _ _
    have hfull : intervalAttained N = Finset.Icc 1 N := by
      ext x; simp only [intervalAttained, Finset.mem_filter, and_iff_left_iff_imp]
      intro hx; rw [Finset.mem_Icc] at hx; exact hsurj x hx.1
    have hcard : (intervalAttained N).card = N := by rw [hfull]; simp [Nat.card_Icc]
    rw [hcard]
    have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    nlinarith
  · intro hlim m hm
    by_contra hmiss
    push Not at hmiss
    let d := (word m).length
    have hε : (0 : ℝ) < 9 / (10 : ℝ) ^ (d + 2) := by positivity
    obtain ⟨N, hN, hgt⟩ := hlim (9 / (10 : ℝ) ^ (d + 2)) hε (10 ^ (d + 1))
    have hdrop := missing_interval_density_drop hm hmiss hN
    linarith

/-- Exact equivalence between Benford prefix coverage and surjectivity of OEIS A303462
(dual to suffix coverage + descent). -/
theorem prefix_coverage_iff_surjective :
    (∀ m ≥ 1, ∃ i ≥ 1, a i = m) ↔
      ∀ m ≥ 1, ∃ t ≥ 1, ∃ i ≥ 1,
        (10 * m + 1) * 10 ^ (t - 1) ≤ a i ∧ a i < (10 * m + 10) * 10 ^ (t - 1) := by
  constructor
  · intro hsurj m hm
    obtain ⟨i, hi, hai⟩ := hsurj (10 * m + 1) (by omega)
    exact ⟨1, le_rfl, i, hi, by simp [hai], by simp [hai]⟩
  · intro hcov m hm
    by_contra hmiss
    push Not at hmiss
    obtain ⟨t, ht, i, hi, hlo, hhi⟩ := hcov m hm
    exact missing_kills_prefix_cone hm hmiss ht hlo hhi i hi rfl

/-- Simultaneous residue-class shell drop: a single missing `d`-digit integer `m` removes at least
`9 * 10 ^ (n - d - 1 - s)` integers (density `10^(-d)`) from EVERY residue class `r (mod 10^s)`
inside every decimal shell `[10^(n - 1), 10^n)` (`n ≥ d + 1 + s`). -/
theorem missing_residue_shell_drop {m : ℕ} (hm : 1 ≤ m) (hmiss : ∀ i ≥ 1, a i ≠ m)
    {s r n : ℕ} (hr : r < 10 ^ s) (hn : (word m).length + 1 + s ≤ n) :
    ((shellAttained n).filter fun x => x % 10 ^ s = r).card +
      9 * 10 ^ (n - (word m).length - 1 - s) ≤ 9 * 10 ^ (n - 1 - s) := by
  let d := (word m).length
  have hm_ne : m ≠ 0 := by omega
  have hd_eq : d = (Nat.digits 10 m).length := by unfold d word; rw [List.length_reverse]
  have hd : 1 ≤ d := by rw [hd_eq]; exact List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hm_ne)
  have hm_lo : 10 ^ (d - 1) ≤ m := by
    have hlog := Nat.length_digits 10 m (by decide) hm_ne
    have hlg : Nat.log 10 m = d - 1 := by omega
    rw [← hlg]; exact Nat.pow_log_le_self 10 hm_ne
  have hm_hi : m < 10 ^ d := by rw [hd_eq]; exact Nat.lt_base_pow_length_digits (by decide : 1 < 10)
  let e := n - d - 1 - s
  let resShell := (Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter fun x => x % 10 ^ s = r
  let resAtt := (shellAttained n).filter fun x => x % 10 ^ s = r
  let resCone := (Finset.Ico ((10 * m + 1) * 10 ^ e) ((10 * m + 10) * 10 ^ e)).image
    (fun q => q * 10 ^ s + r)
  have hpow_es : 10 ^ e * 10 ^ s = 10 ^ (n - d - 1) := by rw [← pow_add]; congr 1; omega
  have hcone_sub : resCone ⊆ resShell := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_Ico] at hq
    rw [Finset.mem_filter, Finset.mem_Ico]
    have hlo_q : (10 * m + 1) * 10 ^ (n - d - 1) ≤ q * 10 ^ s := by
      have := Nat.mul_le_mul_right (10 ^ s) hq.1
      rwa [mul_assoc, hpow_es] at this
    have hhi_q : (q + 1) * 10 ^ s ≤ (10 * m + 10) * 10 ^ (n - d - 1) := by
      have := Nat.mul_le_mul_right (10 ^ s) (show q + 1 ≤ (10 * m + 10) * 10 ^ e by omega)
      rwa [mul_assoc, hpow_es] at this
    have hpow_lo : 10 ^ (n - 1) = 10 ^ d * 10 ^ (n - d - 1) := by rw [← pow_add]; congr 1; omega
    have hpow_hi : 10 ^ n = 10 ^ (d + 1) * 10 ^ (n - d - 1) := by rw [← pow_add]; congr 1; omega
    have h10_lo : 10 ^ d ≤ 10 * m + 1 := by
      have : 10 ^ d = 10 * 10 ^ (d - 1) := by rw [← pow_succ']; congr 1; omega
      omega
    have h10_hi : 10 * m + 10 ≤ 10 ^ (d + 1) := by rw [pow_succ']; omega
    have hlo_s : 10 ^ (n - 1) ≤ (10 * m + 1) * 10 ^ (n - d - 1) := by
      rw [hpow_lo]; exact Nat.mul_le_mul_right _ h10_lo
    have hhi_s : (10 * m + 10) * 10 ^ (n - d - 1) ≤ 10 ^ n := by
      rw [hpow_hi]; exact Nat.mul_le_mul_right _ h10_hi
    have hq_add : (q + 1) * 10 ^ s = q * 10 ^ s + 10 ^ s := by rw [add_mul, one_mul]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
  have hdisj : Disjoint resAtt resCone := by
    rw [Finset.disjoint_left]
    intro x hxA hxC
    rw [Finset.mem_filter, shellAttained, Finset.mem_filter] at hxA
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hxC
    rw [Finset.mem_Ico] at hq
    have hlo_q : (10 * m + 1) * 10 ^ (n - d - 1) ≤ q * 10 ^ s := by
      have := Nat.mul_le_mul_right (10 ^ s) hq.1
      rwa [mul_assoc, hpow_es] at this
    have hhi_q : (q + 1) * 10 ^ s ≤ (10 * m + 10) * 10 ^ (n - d - 1) := by
      have := Nat.mul_le_mul_right (10 ^ s) (show q + 1 ≤ (10 * m + 10) * 10 ^ e by omega)
      rwa [mul_assoc, hpow_es] at this
    have hq_add : (q + 1) * 10 ^ s = q * 10 ^ s + 10 ^ s := by rw [add_mul, one_mul]
    obtain ⟨i, hi, hai⟩ := hxA.1.2
    exact missing_kills_prefix_cone hm hmiss (t := n - d) (by omega)
      (by omega) (by omega) i hi hai
  have hatt_sub : resAtt ⊆ resShell := by
    intro x hx
    rw [Finset.mem_filter, shellAttained, Finset.mem_filter] at hx
    exact Finset.mem_filter.mpr ⟨hx.1.1, hx.2⟩
  have hsum_le : resAtt.card + resCone.card ≤ resShell.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hatt_sub hcone_sub)
  have hinj : Function.Injective (fun q : ℕ => q * 10 ^ s + r) := by
    intro q₁ q₂ h
    dsimp only at h
    have hpos : 0 < 10 ^ s := by positivity
    have : q₁ * 10 ^ s = q₂ * 10 ^ s := by omega
    exact Nat.eq_of_mul_eq_mul_right hpos this
  have hcone_card : resCone.card = 9 * 10 ^ e := by
    rw [Finset.card_image_of_injective _ hinj, Nat.card_Ico]
    have : (10 * m + 10) * 10 ^ e - (10 * m + 1) * 10 ^ e =
        ((10 * m + 10) - (10 * m + 1)) * 10 ^ e := (Nat.sub_mul _ _ _).symm
    rw [this]; congr 1; omega
  have hshell_eq : resShell = (Finset.Ico (10 ^ (n - 1 - s)) (10 ^ (n - s))).image
      (fun q => q * 10 ^ s + r) := by
    ext x
    simp only [resShell, Finset.mem_filter, Finset.mem_Ico, Finset.mem_image]
    have hpow1 : 10 ^ (n - 1 - s) * 10 ^ s = 10 ^ (n - 1) := by rw [← pow_add]; congr 1; omega
    have hpow2 : 10 ^ (n - s) * 10 ^ s = 10 ^ n := by rw [← pow_add]; congr 1; omega
    constructor
    · rintro ⟨⟨hx1, hx2⟩, hmod⟩
      refine ⟨x / 10 ^ s, ⟨?_, ?_⟩, ?_⟩
      · have hpos : 0 < 10 ^ s := by positivity
        exact (Nat.le_div_iff_mul_le hpos).mpr (by rw [hpow1]; exact hx1)
      · have hpos : 0 < 10 ^ s := by positivity
        exact (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [hpow2]; exact hx2)
      · rw [← hmod, mul_comm]; exact Nat.div_add_mod x (10 ^ s)
    · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
      have h1 : 10 ^ (n - 1) ≤ q * 10 ^ s := by
        rw [← hpow1]; exact Nat.mul_le_mul_right _ hq1
      have h2 : (q + 1) * 10 ^ s ≤ 10 ^ n := by
        rw [← hpow2]; exact Nat.mul_le_mul_right _ (by omega)
      have hq_add : (q + 1) * 10 ^ s = q * 10 ^ s + 10 ^ s := by rw [add_mul, one_mul]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
  have hshell_card : resShell.card = 9 * 10 ^ (n - 1 - s) := by
    rw [hshell_eq, Finset.card_image_of_injective _ hinj, Nat.card_Ico]
    have : 10 ^ (n - s) = 10 * 10 ^ (n - 1 - s) := by rw [← pow_succ']; congr 1; omega
    omega
  rw [hcone_card, hshell_card] at hsum_le
  exact hsum_le

/-- No two consecutive proper decimal prefixes of `a (k + 1)` can both be missing from `terms k`. -/
theorem prefix_no_two_consecutive_missing {k j : ℕ} (hj1 : 1 ≤ j) (hj2 : j + 1 < (W k).length) :
    (∃ i < k, a (i + 1) = a (k + 1) / 10 ^ ((W k).length - j)) ∨
    (∃ i < k, a (i + 1) = a (k + 1) / 10 ^ ((W k).length - (j + 1))) := by
  by_contra hboth
  push Not at hboth
  obtain ⟨hmiss1, hmiss2⟩ := hboth
  let m₁ := a (k + 1) / 10 ^ ((W k).length - j)
  let m₂ := a (k + 1) / 10 ^ ((W k).length - (j + 1))
  have hwm₁ : word m₁ = (W k).take j := by
    have h := word_div_pow ((W k).length - j) (a (k + 1)) (by change _ ≤ (W k).length; omega)
    have hsub : (word (a (k + 1))).length - ((W k).length - j) = j := by change (W k).length - _ = j; omega
    rw [hsub] at h; exact h
  have hwm₂ : word m₂ = (W k).take (j + 1) := by
    have h := word_div_pow ((W k).length - (j + 1)) (a (k + 1)) (by change _ ≤ (W k).length; omega)
    have hsub : (word (a (k + 1))).length - ((W k).length - (j + 1)) = j + 1 := by change (W k).length - _ = j + 1; omega
    rw [hsub] at h; exact h
  have hlen₁ : (word m₁).length = j := by rw [hwm₁, List.length_take]; omega
  have hlen₂ : (word m₂).length = j + 1 := by rw [hwm₂, List.length_take]; omega
  have hm₁_pos : 1 ≤ m₁ := by
    cases hm0 : m₁ with
    | zero => rw [hm0] at hlen₁; simp [word] at hlen₁; omega
    | succ _ => omega
  have hm₂_pos : 1 ≤ m₂ := by
    cases hm0 : m₂ with
    | zero => rw [hm0] at hlen₂; simp [word] at hlen₂
    | succ _ => omega
  have hev₁ := (prefix_proper_forces_even_zero hm₁_pos (by rw [hwm₁]; exact List.take_prefix j (W k))
    (by omega) hmiss1).1
  have hev₂ := (prefix_proper_forces_even_zero hm₂_pos (by rw [hwm₂]; exact List.take_prefix (j + 1) (W k))
    (by omega) hmiss2).1
  omega

/-- At least `((W k).length - 1) / 2` proper decimal prefixes of `a (k + 1)` already appeared
strictly earlier in `terms k`. -/
theorem at_least_half_prefixes_earlier (k : ℕ) :
    ((W k).length - 1) / 2 ≤
      ((Finset.Ico 1 (W k).length).filter fun j =>
        ∃ i < k, a (i + 1) = a (k + 1) / 10 ^ ((W k).length - j)).card := by
  let S := (Finset.Ico 1 (W k).length).filter fun j =>
    ∃ i < k, a (i + 1) = a (k + 1) / 10 ^ ((W k).length - j)
  let m := ((W k).length - 1) / 2
  have hpair : ∀ t < m, ∃ j ∈ S, j = 2 * t + 1 ∨ j = 2 * t + 2 := by
    intro t ht
    have hlt : (2 * t + 1) + 1 < (W k).length := by omega
    rcases prefix_no_two_consecutive_missing (k := k) (j := 2 * t + 1) (by omega) hlt with h1 | h2
    · exact ⟨2 * t + 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, h1⟩, .inl rfl⟩
    · exact ⟨2 * t + 2, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, h2⟩, .inr rfl⟩
  let f : ℕ → ℕ := fun t => if h : t < m then (hpair t h).choose else 0
  have hf_mem : ∀ t ∈ Finset.range m, f t ∈ S := by
    intro t ht
    have htm : t < m := Finset.mem_range.mp ht
    dsimp [f]; rw [dif_pos htm]
    exact (hpair t htm).choose_spec.1
  have hf_inj : Set.InjOn f (Finset.range m) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have h1 : t₁ < m := Finset.mem_range.mp ht₁
    have h2 : t₂ < m := Finset.mem_range.mp ht₂
    dsimp [f] at heq
    rw [dif_pos h1, dif_pos h2] at heq
    have hs1 := (hpair t₁ h1).choose_spec.2
    have hs2 := (hpair t₂ h2).choose_spec.2
    omega
  have hcard := Finset.card_le_card_of_injOn f hf_mem hf_inj
  simpa only [Finset.card_range] using hcard

private lemma full_benford_has_prefix : ∀ r m x : ℕ, 1 ≤ m →
    m * 10 ^ r ≤ x → x < (m + 1) * 10 ^ r →
    word m <+: word x ∧ (word x).length = (word m).length + r
  | 0, m, x, _, hlo, hhi => by
    simp only [pow_zero, mul_one] at hlo hhi
    have hxm : x = m := by omega
    subst hxm; exact ⟨List.prefix_rfl, by omega⟩
  | r + 1, m, x, hm, hlo, hhi => by
    have hlo' : m * 10 ^ r ≤ x / 10 := by
      rw [pow_succ, ← mul_assoc] at hlo
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr hlo
    have hhi' : x / 10 < (m + 1) * 10 ^ r := by
      rw [pow_succ, ← mul_assoc] at hhi
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr hhi
    obtain ⟨hpre, hlen⟩ := full_benford_has_prefix r m (x / 10) hm hlo' hhi'
    have hx_pos : 0 < x := by
      have h1 : 0 < 10 ^ (r + 1) := by positivity
      have h2 : 0 < m * 10 ^ (r + 1) := Nat.mul_pos hm h1
      omega
    have hwx : word x = word (x / 10) ++ [x % 10] := by
      unfold word
      rw [Nat.digits_def' (by decide : 1 < 10) hx_pos, List.reverse_cons]
    refine ⟨?_, ?_⟩
    · rw [hwx]; exact hpre.trans (List.prefix_append _ _)
    · rw [hwx, List.length_append, List.length_singleton, hlen]; omega

/-- Full Benford-interval exclusion for a missing pair `(m, 10 * m)`: if neither `m` nor `10 * m`
ever appears in OEIS A303462, then for every `t ≥ 2`, NO integer in the entire interval
`[m * 10^t, (m + 1) * 10^t)` ever appears in OEIS A303462. -/
theorem missing_pair_kills_full_benford_cone {m : ℕ} (hm : 1 ≤ m)
    (hmiss1 : ∀ i ≥ 1, a i ≠ m) (hmiss10 : ∀ i ≥ 1, a i ≠ 10 * m)
    {t x : ℕ} (ht : 2 ≤ t) (hlo : m * 10 ^ t ≤ x) (hhi : x < (m + 1) * 10 ^ t) :
    ∀ i ≥ 1, a i ≠ x := by
  intro i hi hax
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  obtain ⟨hpre, hlen⟩ := full_benford_has_prefix t m x hm hlo hhi
  have hpre_k : word m <+: W k := by simpa only [W, hax] using hpre
  have hlen_k : (W k).length = (word m).length + t := by simpa only [W, hax] using hlen
  have h1 := prefix_proper_forces_even_zero hm hpre_k (by omega)
    (fun j _ => hmiss1 (j + 1) (by omega))
  have h10_word : word (10 * m) = word m ++ [0] := by
    have hpos : 0 < 10 * m := by omega
    unfold word
    rw [Nat.digits_def' (by decide : 1 < 10) hpos]
    have hmod : (10 * m) % 10 = 0 := by omega
    have hdiv : (10 * m) / 10 = m := by omega
    rw [hmod, hdiv, List.reverse_cons]
  have hpre10 : word (10 * m) <+: W k := by
    obtain ⟨tail, htail⟩ := hpre_k
    cases tail with
    | nil =>
      have := congrArg List.length htail
      simp at this; omega
    | cons d rest =>
      have hd0 : d = 0 := by
        have hget : (W k).getD (word m).length 0 = d := by
          rw [← htail, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]; simp
        exact hget.symm.trans h1.2
      subst hd0
      exact ⟨rest, by rw [h10_word, List.append_assoc]; simpa using htail⟩
  have hlen10 : (word (10 * m)).length = (word m).length + 1 := by
    rw [h10_word, List.length_append, List.length_singleton]
  have h2 := prefix_proper_forces_even_zero (by omega : 1 ≤ 10 * m) hpre10 (by omega)
    (fun j _ => hmiss10 (j + 1) (by omega))
  omega

end
end Suffix303

#print axioms Suffix303.prefix_proper_forces_even_zero
#print axioms Suffix303.prefix_nonzero_forces_earlier
#print axioms Suffix303.nonzero_digit_prefix_earlier
#print axioms Suffix303.missing_kills_prefix_cone
#print axioms Suffix303.missing_shell_card_upper_bound
#print axioms Suffix303.missing_interval_density_drop
#print axioms Suffix303.shell_upper_density_one_iff_surjective
#print axioms Suffix303.upper_natural_density_one_iff_surjective
#print axioms Suffix303.prefix_coverage_iff_surjective
#print axioms Suffix303.missing_residue_shell_drop
#print axioms Suffix303.prefix_no_two_consecutive_missing
#print axioms Suffix303.at_least_half_prefixes_earlier
#print axioms Suffix303.missing_pair_kills_full_benford_cone
