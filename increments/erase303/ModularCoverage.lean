import AffineParity
/-!
# Unconditional Full Modular Coverage and Arbitrary CRT Suffixes in OEIS A303462

Proves unconditionally that OEIS A303462 intersects EVERY arithmetic progression `{q * k + r}`
infinitely often — extending `Residue.lean` (moduli `10^d`) to EVERY positive integer modulus `q ≥ 1`
(including all primes `3, 7, 11, 13, ...` and all composite moduli):

* `every_mod_and_suffix`: for every modulus `m ≥ 1` coprime to `10`, every residue `r < m`,
  every decimal suffix `w : ℕ → ℕ` of length `d` (`∀ t < d, w t < 10`), and every bound `M : ℕ`,
  there exists `i ≥ 1` such that `M ≤ a i`, `a i % m = r`, and the last `d` decimal digits of
  `a i` equal `w`.
* `every_residue_mod_any_q`: for EVERY positive integer `q ≥ 1`, EVERY residue `r < q`, and
  EVERY bound `M : ℕ`, there exists `i ≥ 1` with `M ≤ a i` and `a i % q = r`.
* `infinitely_many_mod_q`: for EVERY `q ≥ 1` and `r < q`, `{i ≥ 1 | a i % q = r}` is infinite
  (`Set.Infinite`).
* `divisible_infinitely_often`: every positive integer `q ≥ 1` divides infinitely many terms of
  OEIS A303462.
* `coprime_infinitely_often`: for every `q ≥ 1`, infinitely many terms of OEIS A303462 are coprime
  to `q`.
* `every_digit_sum_mod_nine`: every residue modulo `9` is attained by the decimal digit sum of
  infinitely many terms of OEIS A303462.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

private lemma factor_two_five : ∀ q : ℕ, 1 ≤ q →
    ∃ a b m : ℕ, 1 ≤ m ∧ q = 2 ^ a * 5 ^ b * m ∧ Nat.Coprime m 10 := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq
    by_cases h2 : 2 ∣ q
    · obtain ⟨q', rfl⟩ := h2
      have hq'1 : 1 ≤ q' := by omega
      have hq'lt : q' < 2 * q' := by omega
      obtain ⟨a, b, m, hm, hmul, hcop⟩ := ih q' hq'lt hq'1
      refine ⟨a + 1, b, m, hm, ?_, hcop⟩
      rw [hmul, pow_succ]; ring
    · by_cases h5 : 5 ∣ q
      · obtain ⟨q', rfl⟩ := h5
        have hq'1 : 1 ≤ q' := by omega
        have hq'lt : q' < 5 * q' := by omega
        obtain ⟨a, b, m, hm, hmul, hcop⟩ := ih q' hq'lt hq'1
        refine ⟨a, b + 1, m, hm, ?_, hcop⟩
        rw [hmul, pow_succ]; ring
      · refine ⟨0, 0, q, hq, by simp, ?_⟩
        have hc2 : Nat.Coprime q 2 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2 |>.symm
        have hc5 : Nat.Coprime q 5 := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr h5 |>.symm
        exact hc2.mul_right hc5

private lemma ofDigits_eq_sum : ∀ l : List ℕ,
    Nat.ofDigits 10 l = ∑ i ∈ Finset.range l.length, l.getD i 0 * 10 ^ i
  | [] => by simp
  | d :: t => by
    rw [Nat.ofDigits_cons, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, pow_zero, mul_one, List.getD_cons_succ]
    rw [ofDigits_eq_sum t, Finset.mul_sum]
    have hcongr : ∀ i ∈ Finset.range t.length,
        10 * (t.getD i 0 * 10 ^ i) = t.getD i 0 * 10 ^ (i + 1) := fun i _ => by
      rw [pow_succ]; ring
    rw [Finset.sum_congr rfl hcongr, add_comm]

private lemma sum_pow_ten_lt (s : ℕ) :
    ∑ e ∈ Finset.range s, 10 ^ e < 10 ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have : 1 ≤ 10 ^ s := Nat.one_le_pow _ _ (by decide)
    omega

private lemma pow_hundred_totient_modEq {m : ℕ} (hm : 1 ≤ m) (hcop : Nat.Coprime m 10) :
    100 ^ (max (Nat.totient m) 1) ≡ 1 [MOD m] := by
  by_cases hm1 : m = 1
  · subst hm1; exact Nat.modEq_one
  · have htot_pos : 0 < Nat.totient m := Nat.totient_pos.mpr (by omega)
    have hmax : max (Nat.totient m) 1 = Nat.totient m := max_eq_left (by omega)
    rw [hmax]
    have hcop100 : Nat.Coprime 100 m := by
      have h10 : Nat.Coprime 10 m := hcop.symm
      simpa using h10.mul_left h10
    exact Nat.ModEq.pow_totient hcop100

private lemma exists_shift_modEq {m a₀ u target : ℕ} (hm : 1 ≤ m) (hcop : Nat.Coprime m u) :
    ∃ t < m, (a₀ + t * u) % m = target % m := by
  let f : Fin m → Fin m := fun t => ⟨(a₀ + t.val * u) % m, Nat.mod_lt _ (by omega)⟩
  have hinj : Function.Injective f := by
    intro t₁ t₂ heq
    have hval : (a₀ + t₁.val * u) % m = (a₀ + t₂.val * u) % m := congrArg Fin.val heq
    apply Fin.ext
    wlog hle : t₁.val ≤ t₂.val generalizing t₁ t₂
    · exact (this heq.symm hval.symm (by omega)).symm
    have hme : a₀ + t₁.val * u ≡ a₀ + t₂.val * u [MOD m] := hval
    have hme' : t₁.val * u ≡ t₂.val * u [MOD m] := Nat.ModEq.add_left_cancel' a₀ hme
    have hdvd : m ∣ (t₂.val - t₁.val) * u := by
      rw [Nat.sub_mul]
      exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right u hle)).mp hme'
    have hdvd2 : m ∣ t₂.val - t₁.val := hcop.dvd_of_dvd_mul_right hdvd
    have hlt : t₂.val - t₁.val < m := by omega
    have hz : t₂.val - t₁.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd2 hlt
    omega
  have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hinj
  obtain ⟨t, ht⟩ := hsurj ⟨target % m, Nat.mod_lt _ (by omega)⟩
  exact ⟨t.val, t.isLt, congrArg Fin.val ht⟩

private lemma modEq_of_add_right {x y c m : ℕ} (h : (x + c) % m = (y + c) % m) :
    x ≡ y [MOD m] :=
  Nat.ModEq.add_right_cancel' c h

private lemma mod_eq_of_coprime_modEq {x r c m : ℕ} (hcop : Nat.Coprime c m)
    (hc : x ≡ r [MOD c]) (hm : x ≡ r [MOD m]) : x ≡ r [MOD c * m] := by
  wlog hle : r ≤ x generalizing x r
  · exact (this hc.symm hm.symm (by omega)).symm
  have hdvd_c : c ∣ x - r := (Nat.modEq_iff_dvd' hle).mp hc.symm
  have hdvd_m : m ∣ x - r := (Nat.modEq_iff_dvd' hle).mp hm.symm
  exact ((Nat.modEq_iff_dvd' hle).mpr (hcop.mul_dvd_of_dvd_of_dvd hdvd_c hdvd_m)).symm

private lemma sum_modEq_const (m c : ℕ) (f : ℕ → ℕ) :
    ∀ t : ℕ, (∀ j < t, f j ≡ c [MOD m]) → ∑ j ∈ Finset.range t, f j ≡ t * c [MOD m]
  | 0, _ => by simp [Nat.ModEq]
  | s + 1, hf => by
    rw [Finset.sum_range_succ, Nat.add_mul, one_mul]
    exact (sum_modEq_const m c f s (fun j hj => hf j (by omega))).add (hf s (by omega))

private lemma sum_base10_digits_eq : ∀ s x : ℕ, x < 10 ^ s →
    ∑ j ∈ Finset.range s, ((x / 10 ^ j) % 10) * 10 ^ j = x
  | 0, x, hx => by simp at hx; simp [hx]
  | s + 1, x, hx => by
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one, mul_one]
    have hdiv_lt : x / 10 < 10 ^ s := by
      rw [pow_succ'] at hx
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr (by omega)
    have hstep : ∑ j ∈ Finset.range s, ((x / 10 ^ (j + 1)) % 10) * 10 ^ (j + 1) =
        10 * ∑ j ∈ Finset.range s, (((x / 10) / 10 ^ j) % 10) * 10 ^ j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
      rw [pow_succ', Nat.div_div_eq_div_mul]; ring
    rw [hstep, sum_base10_digits_eq s (x / 10) hdiv_lt, add_comm]
    exact Nat.mod_add_div x 10

private lemma ofDigits_modEq_sum_mod_nine : ∀ l : List ℕ, Nat.ofDigits 10 l ≡ l.sum [MOD 9]
  | [] => rfl
  | d :: t => by
    rw [Nat.ofDigits_cons, List.sum_cons]
    have h10 : 10 ≡ 1 [MOD 9] := by decide
    have hmul : 10 * Nat.ofDigits 10 t ≡ 1 * t.sum [MOD 9] :=
      h10.mul (ofDigits_modEq_sum_mod_nine t)
    simpa [one_mul] using (Nat.ModEq.refl d).add hmul

/-- Master CRT + arbitrary decimal suffix theorem on OEIS A303462:
for EVERY modulus `m ≥ 1` coprime to `10`, EVERY residue `r < m`, EVERY finite decimal suffix
`w` of length `d`, and EVERY lower bound `M : ℕ`, there exists `i ≥ 1` with `M ≤ a i`,
`a i % m = r`, and the last `d` digits of `word (a i)` equal to `w`. -/
theorem every_mod_and_suffix {m r d : ℕ} (hm : 1 ≤ m) (hr : r < m) (hcop : Nat.Coprime m 10)
    (w : ℕ → ℕ) (hw : ∀ t < d, w t < 10) (M : ℕ) :
    ∃ i ≥ 1, M ≤ a i ∧ a i % m = r ∧
      d ≤ (word (a i)).length ∧
      ∀ t < d, (word (a i)).getD ((word (a i)).length - d + t) 0 = w t := by
  let P := max (Nat.totient m) 1
  have hP1 : 1 ≤ P := le_max_right _ _
  have hPmod : 100 ^ P ≡ 1 [MOD m] := pow_hundred_totient_modEq hm hcop
  let B := 2 * P * m + 4
  let L_suf := B + d
  let suf : ℕ → ℕ := fun t => if t < B then 5 else if t < L_suf then w (t - B) else 0
  have hsuf_lt : ∀ t : ℕ, suf t < 10 := by
    intro t; dsimp [suf]
    split_ifs with hlt1 hlt2
    · decide
    · exact hw (t - B) (by omega)
    · decide
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp
    (divergent.eventually (Filter.eventually_ge_atTop (M + 10 ^ L_suf)))
  obtain ⟨K₂, hK₂⟩ := wide (L_suf + 1)
  let K₀ := max (max K₁ K₂) 20
  obtain ⟨k, hkK₀, o, ho_eq, ho_get⟩ := every_suffix L_suf suf hsuf_lt K₀
  have hk20 : 20 ≤ k := le_trans (le_max_right _ _) hkK₀
  have hk10 : 10 ≤ k := by omega
  have hroom : (W k).length < cut k := term_len_lt_cut hk10
  have ha_big : M + 10 ^ L_suf ≤ a (k + 1) :=
    hK₁ k (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hkK₀)
  have hlen_big : L_suf + 1 ≤ (W k).length :=
    le_of_lt (hK₂ k (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hkK₀))
  have ho_pos : 1 ≤ o := by omega
  let L := (W k).length
  let δ := if (cut k + o) % 2 = 1 then 0 else 1
  have hδ_le : δ ≤ 1 := by dsimp [δ]; split_ifs <;> omega
  let p_top := o + δ
  let p_j : ℕ → ℕ := fun j => o + δ + 2 + 2 * P * j
  have hp_top_lt : p_top < o + B := by dsimp [p_top, B]; omega
  have hp_j_lt : ∀ j < m, p_j j < o + B := by
    intro j hj; dsimp [p_j, B]
    have h1 : 2 * P * j + 2 * P ≤ 2 * P * m := by
      have : j + 1 ≤ m := by omega
      calc 2 * P * j + 2 * P = 2 * P * (j + 1) := by ring
        _ ≤ 2 * P * m := Nat.mul_le_mul_left _ this
    omega
  have hp_top_free : (cut k + p_top) % 2 = 1 := by dsimp [p_top, δ]; split_ifs <;> omega
  have hp_j_free : ∀ j, (cut k + p_j j) % 2 = 1 := fun j => by
    have hev : (2 * P * j) % 2 = 0 := by rw [mul_assoc]; exact Nat.mul_mod_right 2 (P * j)
    dsimp [p_j, δ]; split_ifs <;> omega
  have hp_top_dig : (W k).getD p_top 0 = 5 := by
    have h := ho_get δ (by dsimp [L_suf, B]; omega)
    dsimp [p_top]; rw [h]; dsimp [suf]; rw [if_pos (by dsimp [B]; omega)]
  have hp_j_dig : ∀ j < m, (W k).getD (p_j j) 0 = 5 := fun j hj => by
    have hltB : δ + 2 + 2 * P * j < B := by
      have := hp_j_lt j hj; dsimp [p_j] at this; omega
    have h := ho_get (δ + 2 + 2 * P * j) (by dsimp [L_suf]; omega)
    have hidx : o + (δ + 2 + 2 * P * j) = p_j j := by dsimp [p_j]; omega
    rw [hidx] at h; rw [h]; dsimp [suf]; rw [if_pos hltB]
  let E_top := L - 1 - p_top
  let E_j : ℕ → ℕ := fun j => L - 1 - p_j j
  let e_min := L - 1 - p_j (m - 1)
  have hE_top_lt : E_top < L_suf := by dsimp [E_top, p_top, L]; omega
  have hE_j_mod : ∀ j < m, 10 ^ (E_j j) ≡ 10 ^ e_min [MOD m] := by
    intro j hj
    have hEq : E_j j = e_min + 2 * P * (m - 1 - j) := by
      have h1 : p_j j ≤ p_j (m - 1) := by
        dsimp [p_j]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
      have h2 : p_j (m - 1) < o + B := hp_j_lt (m - 1) (by omega)
      have hdiff : p_j (m - 1) - p_j j = 2 * P * (m - 1 - j) := by
        dsimp [p_j]
        have : 2 * P * (m - 1) - 2 * P * j = 2 * P * (m - 1 - j) := (Nat.mul_sub _ _ _).symm
        omega
      dsimp [E_j, e_min, L]; omega
    rw [hEq, pow_add]
    have h100 : 10 ^ (2 * P * (m - 1 - j)) = (100 ^ P) ^ (m - 1 - j) := by
      rw [show (100 : ℕ) = 10 ^ 2 by decide, ← pow_mul, ← pow_mul]; congr 1; ring
    rw [h100]
    have hpow1 : (100 ^ P) ^ (m - 1 - j) ≡ 1 ^ (m - 1 - j) [MOD m] := hPmod.pow (m - 1 - j)
    simpa using (Nat.ModEq.refl (10 ^ e_min)).mul hpow1
  have hcop_u : Nat.Coprime m (10 ^ e_min) := hcop.pow_right e_min
  obtain ⟨t, ht_lt, ht_mod⟩ := exists_shift_modEq (a₀ := a (k + 1)) (u := 10 ^ e_min)
    (target := r + 10 ^ E_top) hm hcop_u
  -- Construct `newW` of length `L`: decrement `p_top` (`5 → 4`) and increment `p_j j` (`j < t`, `5 → 6`).
  let newW : List ℕ := List.ofFn fun idx : Fin L =>
    if idx.val = p_top then 4
    else if ∃ j < t, idx.val = p_j j then 6
    else (W k).getD idx.val 0
  have hnew_len : newW.length = L := List.length_ofFn
  have hnew_get : ∀ i < L, newW.getD i 0 =
      if i = p_top then 4 else if ∃ j < t, i = p_j j then 6 else (W k).getD i 0 := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by rw [hnew_len]; exact hi)]
    simp [newW]
  have hne : newW ≠ [] := by
    intro h; have := congrArg List.length h; rw [hnew_len] at this; simp at this; omega
  obtain ⟨d0, rest, hcons⟩ := List.exists_cons_of_ne_nil hne
  have hd0_ne : d0 ≠ 0 := by
    have h0 : d0 = newW.getD 0 0 := by simp [hcons]
    rw [h0, hnew_get 0 (by dsimp [L]; omega)]
    rw [if_neg (by dsimp [p_top]; omega), if_neg (by intro ⟨j, _, hj⟩; dsimp [p_j] at hj; omega)]
    exact lead (step k).1.1
  have hbound : ∀ c ∈ d0 :: rest, c < 10 := by
    intro c hc; rw [← hcons] at hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    have hiL : i < L := by rwa [hnew_len] at hi
    rw [← List.getD_eq_getElem _ _ hi, hnew_get i hiL]
    split_ifs
    · decide
    · decide
    · exact word_bound _ _
  obtain ⟨x, hx_pos, hwx⟩ := encode hd0_ne hbound
  rw [← hcons] at hwx
  have hx_len : (word x).length = L := by rw [hwx, hnew_len]
  -- Exact arithmetic identity: `x + 10 ^ E_top = a (k + 1) + ∑ j < t, 10 ^ (E_j j)`.
  have hval_eq : x + 10 ^ E_top = a (k + 1) + ∑ j ∈ Finset.range t, 10 ^ (E_j j) := by
    have hrev_x : Nat.digits 10 x = newW.reverse := by
      have := congrArg List.reverse hwx; simpa [word] using this
    have hrev_a : Nat.digits 10 (a (k + 1)) = (W k).reverse := by simp [W, word]
    have hx_sum : x = ∑ i ∈ Finset.range L, newW.getD (L - 1 - i) 0 * 10 ^ i := by
      have h1 := ofDigits_eq_sum (Nat.digits 10 x)
      rw [Nat.ofDigits_digits, hrev_x, List.length_reverse, hnew_len] at h1
      rw [h1]; apply Finset.sum_congr rfl; intro i hi
      have hiL : i < L := Finset.mem_range.mp hi
      congr 1
      rw [List.getD_eq_getElem _ _ (by rw [List.length_reverse, hnew_len]; exact hiL),
        List.getElem_reverse, List.getD_eq_getElem _ _ (by rw [hnew_len]; omega)]
      congr 1; omega
    have ha_sum : a (k + 1) = ∑ i ∈ Finset.range L, (W k).getD (L - 1 - i) 0 * 10 ^ i := by
      have h1 := ofDigits_eq_sum (Nat.digits 10 (a (k + 1)))
      rw [Nat.ofDigits_digits, hrev_a, List.length_reverse] at h1
      change a (k + 1) = ∑ i ∈ Finset.range L, (W k).reverse.getD i 0 * 10 ^ i at h1
      rw [h1]; apply Finset.sum_congr rfl; intro i hi
      have hiL : i < L := Finset.mem_range.mp hi
      congr 1
      rw [List.getD_eq_getElem _ _ (by rw [List.length_reverse]; change i < L; exact hiL),
        List.getElem_reverse, List.getD_eq_getElem _ _ (by change L - 1 - i < L; omega)]
    have hE_top_in : E_top ∈ Finset.range L := Finset.mem_range.mpr (by dsimp [E_top, p_top]; omega)
    have hadd_top : x + 10 ^ E_top =
        ∑ i ∈ Finset.range L, (newW.getD (L - 1 - i) 0 + if i = E_top then 1 else 0) * 10 ^ i := by
      rw [hx_sum]
      have hsplit : ∑ i ∈ Finset.range L, (newW.getD (L - 1 - i) 0 + if i = E_top then 1 else 0) * 10 ^ i =
          (∑ i ∈ Finset.range L, newW.getD (L - 1 - i) 0 * 10 ^ i) +
          ∑ i ∈ Finset.range L, (if i = E_top then 1 else 0) * 10 ^ i := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hsplit]
      congr 1
      have hsingle : ∑ i ∈ Finset.range L, (if i = E_top then 1 else 0) * 10 ^ i =
          ∑ i ∈ Finset.range L, if i = E_top then 10 ^ E_top else 0 := by
        apply Finset.sum_congr rfl; intro i _; split_ifs with h <;> simp [h]
      rw [hsingle, Finset.sum_ite_eq' (Finset.range L) E_top, if_pos hE_top_in]
    have hE_inj : Set.InjOn E_j (Finset.range t) := by
      intro j₁ hj₁ j₂ hj₂ heq
      have h1 : j₁ < m := lt_of_lt_of_le (Finset.mem_range.mp hj₁) (le_of_lt ht_lt)
      have h2 : j₂ < m := lt_of_lt_of_le (Finset.mem_range.mp hj₂) (le_of_lt ht_lt)
      have hp1 := hp_j_lt j₁ h1
      have hp2 := hp_j_lt j₂ h2
      have hp_eq : p_j j₁ = p_j j₂ := by dsimp [E_j] at heq; omega
      have hmul : 2 * P * j₁ = 2 * P * j₂ := by dsimp [p_j] at hp_eq; omega
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * P) hmul
    have hadd_j : a (k + 1) + ∑ j ∈ Finset.range t, 10 ^ (E_j j) =
        ∑ i ∈ Finset.range L,
          ((W k).getD (L - 1 - i) 0 + if ∃ j < t, i = E_j j then 1 else 0) * 10 ^ i := by
      rw [ha_sum]
      have hsplit : ∑ i ∈ Finset.range L,
            ((W k).getD (L - 1 - i) 0 + if ∃ j < t, i = E_j j then 1 else 0) * 10 ^ i =
          (∑ i ∈ Finset.range L, (W k).getD (L - 1 - i) 0 * 10 ^ i) +
          ∑ i ∈ Finset.range L, (if ∃ j < t, i = E_j j then 1 else 0) * 10 ^ i := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hsplit]
      congr 1
      have hfilt : ∑ i ∈ Finset.range L, (if ∃ j < t, i = E_j j then 1 else 0) * 10 ^ i =
          ∑ i ∈ (Finset.range L).filter (fun i => ∃ j < t, i = E_j j), 10 ^ i := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp
      rw [hfilt]
      have heq_set : (Finset.range L).filter (fun i => ∃ j < t, i = E_j j) =
          (Finset.range t).image E_j := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨_, j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
        · rintro ⟨j, hj, rfl⟩
          have hjm : j < m := lt_of_lt_of_le hj (le_of_lt ht_lt)
          have hpj := hp_j_lt j hjm
          exact ⟨by dsimp [E_j, p_j]; omega, j, hj, rfl⟩
      rw [heq_set, Finset.sum_image hE_inj]
    rw [hadd_top, hadd_j]
    apply Finset.sum_congr rfl
    intro i hi
    have hiL : i < L := Finset.mem_range.mp hi
    congr 1
    rw [hnew_get (L - 1 - i) (by omega)]
    have hiff_top : L - 1 - i = p_top ↔ i = E_top := by dsimp [E_top, p_top]; omega
    have hiff_j : (∃ j < t, L - 1 - i = p_j j) ↔ (∃ j < t, i = E_j j) := by
      constructor <;> rintro ⟨j, hj, heq⟩ <;> refine ⟨j, hj, ?_⟩
      · have hpj := hp_j_lt j (lt_of_lt_of_le hj (le_of_lt ht_lt)); dsimp [E_j, p_j] at *; omega
      · have hpj := hp_j_lt j (lt_of_lt_of_le hj (le_of_lt ht_lt)); dsimp [E_j, p_j] at *; omega
    by_cases htop : i = E_top
    · have htop' : L - 1 - i = p_top := hiff_top.mpr htop
      have hnotj : ¬∃ j < t, i = E_j j := by
        rintro ⟨j, hj, heq⟩
        have hpj := hp_j_lt j (lt_of_lt_of_le hj (le_of_lt ht_lt))
        dsimp [E_top, E_j, p_top, p_j] at htop heq; omega
      rw [if_pos htop', if_pos htop, if_neg hnotj, htop', hp_top_dig]
    · have htop' : L - 1 - i ≠ p_top := fun h => htop (hiff_top.mp h)
      rw [if_neg htop', if_neg htop]
      by_cases hex : ∃ j < t, i = E_j j
      · have hex' : ∃ j < t, L - 1 - i = p_j j := hiff_j.mpr hex
        obtain ⟨j, hj, heq⟩ := hex'
        rw [if_pos ⟨j, hj, heq⟩, if_pos hex, heq, hp_j_dig j (lt_of_lt_of_le hj (le_of_lt ht_lt))]
      · have hex' : ¬∃ j < t, L - 1 - i = p_j j := fun h => hex (hiff_j.mp h)
        rw [if_neg hex', if_neg hex]
  -- `x < a (k + 1)` because `∑_{j < t} 10^(E_j j) < 10^E_top`.
  have hsum_lt : ∑ j ∈ Finset.range t, 10 ^ (E_j j) < 10 ^ E_top := by
    have hE_inj : Set.InjOn E_j (Finset.range t) := by
      intro j₁ hj₁ j₂ hj₂ heq
      have h1 : j₁ < m := lt_of_lt_of_le (Finset.mem_range.mp hj₁) (le_of_lt ht_lt)
      have h2 : j₂ < m := lt_of_lt_of_le (Finset.mem_range.mp hj₂) (le_of_lt ht_lt)
      have hp1 := hp_j_lt j₁ h1; have hp2 := hp_j_lt j₂ h2
      have hp_eq : p_j j₁ = p_j j₂ := by dsimp [E_j] at heq; omega
      have hmul : 2 * P * j₁ = 2 * P * j₂ := by dsimp [p_j] at hp_eq; omega
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * P) hmul
    have hsub : (Finset.range t).image E_j ⊆ Finset.range E_top := by
      intro e he
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
      have hpj := hp_j_lt j (lt_of_lt_of_le (Finset.mem_range.mp hj) (le_of_lt ht_lt))
      exact Finset.mem_range.mpr (by dsimp [E_j, E_top, p_j, p_top]; omega)
    calc ∑ j ∈ Finset.range t, 10 ^ (E_j j)
        = ∑ e ∈ (Finset.range t).image E_j, 10 ^ e := (Finset.sum_image hE_inj).symm
      _ ≤ ∑ e ∈ Finset.range E_top, 10 ^ e := Finset.sum_le_sum_of_subset hsub
      _ < 10 ^ E_top := sum_pow_ten_lt E_top
  have hx_lt : x < a (k + 1) := by omega
  -- `M ≤ x` because `10 ^ E_top < 10 ^ L_suf` and `M + 10 ^ L_suf ≤ a (k + 1)`.
  have hx_ge_M : M ≤ x := by
    have hpow : 10 ^ E_top < 10 ^ L_suf := Nat.pow_lt_pow_right (by decide : 1 < 10) hE_top_lt
    omega
  -- `Fits (stream k) x` because all modified positions (`p_top` and `p_j j`) are odd (free) and `L < cut k`.
  have hfits : Fits (stream k) x := by
    have hk_fits : Fits (stream k) (a (k + 1)) := (step k).1.2.2
    constructor
    · intro u hu
      rw [List.length_append, hx_len] at hu
      have hu_lt_cut : u < cut k := by change 2 * u < cut k + L at hu; omega
      have hku := hk_fits.1 u (by rw [List.length_append]; exact hu)
      rw [List.getD_append _ _ _ u hu_lt_cut] at hku ⊢
      by_cases hu0 : 2 * u < cut k
      · rw [List.getD_append _ _ _ _ hu0] at hku ⊢; exact hku
      · rw [List.getD_append_right _ _ _ _ (by change cut k ≤ 2 * u; omega)] at hku ⊢
        change (word x).getD (2 * u - cut k) 0 = (stream k).getD u 0
        change (W k).getD (2 * u - cut k) 0 = (stream k).getD u 0 at hku
        have hidx_lt : 2 * u - cut k < L := by change 2 * u < cut k + L at hu; omega
        rw [hwx, hnew_get _ hidx_lt, if_neg (by omega),
          if_neg (by rintro ⟨j, _, heq⟩; have := hp_j_free j; omega)]
        exact hku
    · have hkn := hk_fits.2
      rw [Erasure.next] at hkn ⊢
      change (if 0 < (stream k ++ W k).length ∧ (stream k ++ W k).length % 2 = 0 then
        (stream k ++ W k).getD ((stream k ++ W k).length / 2) 0 else 1) ≠ 0 at hkn
      have hlen_eq : (stream k ++ word x).length = (stream k ++ W k).length := by
        rw [List.length_append, List.length_append, hx_len]
      rw [hlen_eq]
      by_cases hev : 0 < (stream k ++ W k).length ∧ (stream k ++ W k).length % 2 = 0
      · rw [if_pos hev] at hkn ⊢
        have hhalf_lt : (stream k ++ W k).length / 2 < cut k := by
          rw [List.length_append]; change (cut k + L) / 2 < cut k; omega
        rw [List.getD_append _ _ _ _ hhalf_lt] at hkn ⊢
        exact hkn
      · rw [if_neg hev]; decide
  -- Greed forces `x` to appear strictly earlier!
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (earlier hx_pos hfits hx_lt)
  have hi_lt : i < k := by rwa [terms_length] at hi
  have ha_eq : a (i + 1) = x := by
    have eq := terms_getD_eq_a (n := i + 1) (N := k) (by omega) hi_lt
    rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi, he] at eq
    exact eq.symm
  -- Verify `x % m = r`.
  have hsum_mod : ∑ j ∈ Finset.range t, 10 ^ (E_j j) ≡ t * 10 ^ e_min [MOD m] :=
    sum_modEq_const m (10 ^ e_min) (fun j => 10 ^ (E_j j)) t
      (fun j hj => hE_j_mod j (lt_of_lt_of_le hj (le_of_lt ht_lt)))
  have hx_mod_r : x % m = r := by
    have h1 : x + 10 ^ E_top ≡ a (k + 1) + t * 10 ^ e_min [MOD m] := by
      rw [hval_eq]; exact (Nat.ModEq.refl _).add hsum_mod
    have h2 : a (k + 1) + t * 10 ^ e_min ≡ r + 10 ^ E_top [MOD m] := ht_mod
    have h3 : x ≡ r [MOD m] := modEq_of_add_right (h1.trans h2)
    rw [Nat.ModEq, Nat.mod_eq_of_lt hr] at h3
    exact h3
  -- Verify the last `d` digits of `word x` match `w`.
  have hx_suf : ∀ s < d, (word x).getD ((word x).length - d + s) 0 = w s := by
    intro s hs
    rw [hx_len, hwx]
    have hidx : L - d + s = o + B + s := by dsimp [L, L_suf]; omega
    rw [hidx, hnew_get (o + B + s) (by dsimp [L, L_suf]; omega)]
    rw [if_neg (by omega), if_neg (by rintro ⟨j, hj, heq⟩; have := hp_j_lt j (lt_of_lt_of_le hj (le_of_lt ht_lt)); omega)]
    have ho_s := ho_get (B + s) (by dsimp [L_suf]; omega)
    have hadd_eq : o + (B + s) = o + B + s := by omega
    rw [hadd_eq] at ho_s
    rw [ho_s]
    dsimp [suf]; rw [if_neg (by omega), if_pos (by dsimp [L_suf]; omega)]; congr 1; omega
  exact ⟨i + 1, by omega, by rw [ha_eq]; exact hx_ge_M, by rw [ha_eq]; exact hx_mod_r,
    by rw [ha_eq, hx_len]; dsimp [L, L_suf]; omega, by rw [ha_eq]; exact hx_suf⟩

/-- Unconditional full modular coverage: for EVERY positive integer `q ≥ 1`, EVERY residue
`r < q`, and EVERY bound `M : ℕ`, there exists `i ≥ 1` with `M ≤ a i` and `a i % q = r`. -/
theorem every_residue_mod_any_q {q r : ℕ} (hq : 1 ≤ q) (hr : r < q) (M : ℕ) :
    ∃ i ≥ 1, M ≤ a i ∧ a i % q = r := by
  obtain ⟨e2, e5, m, hm, hq_eq, hcop⟩ := factor_two_five q hq
  let d := max e2 e5
  let r25 := r % 10 ^ d
  let w : ℕ → ℕ := fun t => (r25 / 10 ^ (d - 1 - t)) % 10
  have hw : ∀ t < d, w t < 10 := fun t _ => Nat.mod_lt _ (by decide)
  obtain ⟨i, hi, hM, hmod_m, hd_le, hsuf⟩ :=
    every_mod_and_suffix hm (Nat.mod_lt r (by omega)) hcop w hw M
  refine ⟨i, hi, hM, ?_⟩
  -- Show `a i % 10 ^ d = r % 10 ^ d`.
  have hmod_10d : a i % 10 ^ d = r % 10 ^ d := by
    have hsum_ai : a i = ∑ j ∈ Finset.range (word (a i)).length,
        (word (a i)).getD ((word (a i)).length - 1 - j) 0 * 10 ^ j := by
      have h1 := ofDigits_eq_sum (Nat.digits 10 (a i))
      rw [Nat.ofDigits_digits] at h1
      have hlen : (Nat.digits 10 (a i)).length = (word (a i)).length := by unfold word; simp
      rw [hlen] at h1
      conv_lhs => rw [h1]
      apply Finset.sum_congr rfl; intro j hj
      have hjL : j < (word (a i)).length := Finset.mem_range.mp hj
      congr 1
      have hrev : Nat.digits 10 (a i) = (word (a i)).reverse := by simp [word]
      rw [hrev, List.getD_eq_getElem _ _ (by rw [List.length_reverse]; exact hjL),
        List.getElem_reverse, List.getD_eq_getElem _ _ (by omega)]
    have hsplit_ai : a i % 10 ^ d =
        (∑ j ∈ Finset.range d, (word (a i)).getD ((word (a i)).length - 1 - j) 0 * 10 ^ j) % 10 ^ d := by
      have hdecomp : ∑ j ∈ Finset.range (word (a i)).length,
            (word (a i)).getD ((word (a i)).length - 1 - j) 0 * 10 ^ j =
          (∑ j ∈ Finset.range d, (word (a i)).getD ((word (a i)).length - 1 - j) 0 * 10 ^ j) +
          ∑ j ∈ Finset.Ico d (word (a i)).length,
            (word (a i)).getD ((word (a i)).length - 1 - j) 0 * 10 ^ j := by
        rw [← Finset.sum_range_add_sum_Ico _ hd_le]
      have hdvd_hi : 10 ^ d ∣ ∑ j ∈ Finset.Ico d (word (a i)).length,
          (word (a i)).getD ((word (a i)).length - 1 - j) 0 * 10 ^ j := by
        apply Finset.dvd_sum; intro j hj
        have hjd : d ≤ j := (Finset.mem_Ico.mp hj).1
        exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 10 hjd) _
      obtain ⟨q_hi, hq_hi⟩ := hdvd_hi
      conv_lhs => rw [hsum_ai, hdecomp, hq_hi]
      rw [Nat.add_mul_mod_self_left]
    have hsum_w : ∑ j ∈ Finset.range d, (word (a i)).getD ((word (a i)).length - 1 - j) 0 * 10 ^ j =
        ∑ j ∈ Finset.range d, ((r25 / 10 ^ j) % 10) * 10 ^ j := by
      apply Finset.sum_congr rfl; intro j hj
      have hjd : j < d := Finset.mem_range.mp hj
      have hs := hsuf (d - 1 - j) (by omega)
      have hidx : (word (a i)).length - d + (d - 1 - j) = (word (a i)).length - 1 - j := by omega
      rw [hidx] at hs; rw [hs]; dsimp [w]
      have hsub_j : d - 1 - (d - 1 - j) = j := by omega
      rw [hsub_j]
    have hr25_eq : ∑ j ∈ Finset.range d, ((r25 / 10 ^ j) % 10) * 10 ^ j = r25 :=
      sum_base10_digits_eq d r25 (Nat.mod_lt r (by positivity))
    rw [hsplit_ai, hsum_w, hr25_eq, Nat.mod_eq_of_lt (Nat.mod_lt r (by positivity))]
  have hdvd_25 : 2 ^ e2 * 5 ^ e5 ∣ 10 ^ d := by
    have h10 : 10 ^ d = 2 ^ d * 5 ^ d := by rw [show (10 : ℕ) = 2 * 5 by decide, mul_pow]
    rw [h10]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 (le_max_left _ _))
      (Nat.pow_dvd_pow 5 (le_max_right _ _))
  have hme_25 : a i ≡ r [MOD 2 ^ e2 * 5 ^ e5] :=
    Nat.ModEq.of_dvd hdvd_25 hmod_10d
  have hme_m : a i ≡ r [MOD m] := by
    rw [Nat.ModEq, hmod_m]
  have hcop_25 : Nat.Coprime (2 ^ e2 * 5 ^ e5) m := by
    have h10 : Nat.Coprime (2 * 5) m := by simpa using hcop.symm
    have hc2 : Nat.Coprime 2 m := (Nat.coprime_mul_iff_left.mp h10).1
    have hc5 : Nat.Coprime 5 m := (Nat.coprime_mul_iff_left.mp h10).2
    exact (hc2.pow_left e2).mul_left (hc5.pow_left e5)
  have hme_q : a i ≡ r [MOD q] := by
    rw [hq_eq]; exact mod_eq_of_coprime_modEq hcop_25 hme_25 hme_m
  rw [Nat.ModEq, Nat.mod_eq_of_lt hr] at hme_q
  exact hme_q

/-- For every `q ≥ 1` and `r < q`, infinitely many indices `i ≥ 1` satisfy `a i % q = r`. -/
theorem infinitely_many_mod_q {q r : ℕ} (hq : 1 ≤ q) (hr : r < q) :
    Set.Infinite {i : ℕ | 1 ≤ i ∧ a i % q = r} := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  let M := ((Finset.range (N + 1)).image (fun j => a j)).sup id + 1
  obtain ⟨i, hi, hM, hmod⟩ := every_residue_mod_any_q hq hr M
  refine ⟨i, ⟨hi, hmod⟩, ?_⟩
  by_contra hle
  have hle' : i ≤ N := by omega
  have hmem : a i ∈ (Finset.range (N + 1)).image (fun j => a j) :=
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
  have hsup : a i ≤ ((Finset.range (N + 1)).image (fun j => a j)).sup id :=
    Finset.le_sup (f := id) hmem
  dsimp [M] at hM; omega

/-- Every positive integer `q ≥ 1` divides infinitely many terms of OEIS A303462. -/
theorem divisible_infinitely_often {q : ℕ} (hq : 1 ≤ q) :
    Set.Infinite {i : ℕ | 1 ≤ i ∧ q ∣ a i} := by
  have h := infinitely_many_mod_q hq (r := 0) (by omega)
  refine h.mono ?_
  intro i ⟨hi, hmod⟩
  exact ⟨hi, Nat.dvd_of_mod_eq_zero hmod⟩

/-- For every `q ≥ 1`, infinitely many terms of OEIS A303462 are coprime to `q`. -/
theorem coprime_infinitely_often {q : ℕ} (hq : 1 ≤ q) :
    Set.Infinite {i : ℕ | 1 ≤ i ∧ Nat.Coprime (a i) q} := by
  by_cases hq1 : q = 1
  · subst hq1
    have h := infinitely_many_mod_q (q := 1) (r := 0) le_rfl (by decide)
    refine h.mono ?_
    intro i ⟨hi, _⟩
    exact ⟨hi, Nat.coprime_one_right _⟩
  · have h := infinitely_many_mod_q hq (r := 1) (by omega)
    refine h.mono ?_
    intro i ⟨hi, hmod⟩
    refine ⟨hi, ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod]
    simp

/-- Every residue modulo `9` is attained by the decimal digit sum of infinitely many terms
of OEIS A303462. -/
theorem every_digit_sum_mod_nine {r : ℕ} (hr : r < 9) :
    Set.Infinite {i : ℕ | 1 ≤ i ∧ (Nat.digits 10 (a i)).sum % 9 = r} := by
  have h := infinitely_many_mod_q (q := 9) (r := r) (by decide) hr
  refine h.mono ?_
  intro i ⟨hi, hmod⟩
  refine ⟨hi, ?_⟩
  have h9 : (Nat.digits 10 (a i)).sum ≡ a i [MOD 9] := by
    have h1 := ofDigits_modEq_sum_mod_nine (Nat.digits 10 (a i))
    rw [Nat.ofDigits_digits] at h1
    exact h1.symm
  rw [Nat.ModEq] at h9
  rw [h9, hmod]

end
end Suffix303

#print axioms Suffix303.every_mod_and_suffix
#print axioms Suffix303.every_residue_mod_any_q
#print axioms Suffix303.infinitely_many_mod_q
#print axioms Suffix303.divisible_infinitely_often
#print axioms Suffix303.coprime_infinitely_often
#print axioms Suffix303.every_digit_sum_mod_nine
