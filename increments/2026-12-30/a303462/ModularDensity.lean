import TermLengthLaw
import AffineParity
/-!
# Quantitative Polynomial Density and Log-Density `1` in Every Arithmetic Progression `r (mod q)`

Generalizes `ResidueDense.lean` (which handles power-of-ten moduli `10^d`) and
`ModularCoverage.lean` (which shows every arithmetic progression `{q * k + r}` is hit infinitely
often) to **explicit quantitative polynomial-denominator density** and **exact logarithmic
density `1`** in EVERY arithmetic progression `r (mod q)` for EVERY positive integer modulus `q ≥ 1`
(every prime `p`, every composite `q`, and every residue `r < q`):

* `attainedModAnyCount n q r`: number of positive attained values `< 10^n` of OEIS A303462
  satisfying `x % q = r`.
* `mod_any_transfer_from_pow10`: for every `q ≥ 1` and `r < q`, there exist an explicit suffix
  length `L_suf` and target residue `S_suf < 10^L_suf` (depending only on `q` and `r`) such that
  for ALL `n : ℕ`,
  `attainedModCount n L_suf S_suf ≤ attainedModAnyCount n q r + 21`
  via an **exact 1-to-1 (injective) free-digit CRT adjustment map** `y ↦ Φ(y)` preserving
  `y / 10^L_suf` with zero carry/borrow across `10^L_suf`.
* `mod_any_dense_poly`: for every `q ≥ 1` and `r < q`, there exist constants `C, E, N₀` (`1 ≤ C`)
  such that `10^n ≤ C * n^E * attainedModAnyCount n q r` for all `n ≥ N₀`.
* `mod_any_log_density_one`: for every `q ≥ 1` and `r < q`,
  `Real.logb 10 (attainedModAnyCount n q r : ℝ) / n → 1` as `n → ∞`.
* `multiples_log_density_one`, `coprime_log_density_one`, and `digit_sum_mod_nine_log_density_one`:
  every divisibility class `q ∣ x`, coprimality class `Nat.Coprime x q`, and digit-sum class
  `(Nat.digits 10 x).sum % 9 = r` attains logarithmic density `1` in OEIS A303462.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

/-- Number of positive attained values `< 10^n` of OEIS A303462 congruent to `r` modulo `q`. -/
def attainedModAnyCount (n q r : ℕ) : ℕ :=
  ((Finset.range (10 ^ n)).filter fun x =>
    1 ≤ x ∧ x % q = r ∧ ∃ i : ℕ, 1 ≤ i ∧ a i = x).card

private lemma factor_two_five' : ∀ q : ℕ, 1 ≤ q →
    ∃ a b m : ℕ, 1 ≤ m ∧ q = 2 ^ a * 5 ^ b * m ∧ Nat.Coprime m 10 := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq
    by_cases h2 : 2 ∣ q
    · obtain ⟨q', rfl⟩ := h2
      obtain ⟨a, b, m, hm, hmul, hcop⟩ := ih q' (by omega) (by omega)
      refine ⟨a + 1, b, m, hm, ?_, hcop⟩
      rw [hmul, pow_succ]; ring
    · by_cases h5 : 5 ∣ q
      · obtain ⟨q', rfl⟩ := h5
        obtain ⟨a, b, m, hm, hmul, hcop⟩ := ih q' (by omega) (by omega)
        refine ⟨a, b + 1, m, hm, ?_, hcop⟩
        rw [hmul, pow_succ]; ring
      · refine ⟨0, 0, q, hq, by simp, ?_⟩
        have hc2 : Nat.Coprime q 2 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2 |>.symm
        have hc5 : Nat.Coprime q 5 := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr h5 |>.symm
        exact hc2.mul_right hc5

private lemma ofDigits_eq_sum' : ∀ l : List ℕ,
    Nat.ofDigits 10 l = ∑ i ∈ Finset.range l.length, l.getD i 0 * 10 ^ i
  | [] => by simp
  | d :: t => by
    rw [Nat.ofDigits_cons, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, pow_zero, mul_one, List.getD_cons_succ]
    rw [ofDigits_eq_sum' t, Finset.mul_sum]
    have hcongr : ∀ i ∈ Finset.range t.length,
        10 * (t.getD i 0 * 10 ^ i) = t.getD i 0 * 10 ^ (i + 1) := fun i _ => by
      rw [pow_succ]; ring
    rw [Finset.sum_congr rfl hcongr, add_comm]

private lemma sum_pow_ten_lt' (s : ℕ) :
    ∑ e ∈ Finset.range s, 10 ^ e < 10 ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have : 1 ≤ 10 ^ s := Nat.one_le_pow _ _ (by decide)
    omega

private lemma sum_digits_lt_pow : ∀ s (f : ℕ → ℕ), (∀ i < s, f i < 10) →
    ∑ i ∈ Finset.range s, f i * 10 ^ i < 10 ^ s
  | 0, _, _ => by simp
  | s + 1, f, hf => by
    rw [Finset.sum_range_succ, pow_succ']
    have h1 := sum_digits_lt_pow s f (fun i hi => hf i (by omega))
    have h2 : f s ≤ 9 := by have := hf s (by omega); omega
    have hmul : f s * 10 ^ s ≤ 9 * 10 ^ s := Nat.mul_le_mul_right _ h2
    omega

private lemma sum_digits_div_mod : ∀ s (f : ℕ → ℕ), (∀ i < s, f i < 10) →
    ∀ j < s, ((∑ i ∈ Finset.range s, f i * 10 ^ i) / 10 ^ j) % 10 = f j
  | 0, _, _, j, hj => by omega
  | s + 1, f, hf, 0, _ => by
    rw [Finset.sum_range_succ', pow_zero, Nat.div_one, mul_one]
    have hdvd : 10 ∣ ∑ i ∈ Finset.range s, f (i + 1) * 10 ^ (i + 1) := by
      apply Finset.dvd_sum; intro i _
      rw [pow_succ]; exact dvd_mul_of_dvd_right (dvd_mul_left 10 _) _
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (hf 0 (by omega))]
  | s + 1, f, hf, j + 1, hj => by
    rw [Finset.sum_range_succ', pow_zero, mul_one]
    have h10 : ∑ i ∈ Finset.range s, f (i + 1) * 10 ^ (i + 1) =
        10 * ∑ i ∈ Finset.range s, f (i + 1) * 10 ^ i := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; rw [pow_succ']; ring
    rw [h10, pow_succ', ← Nat.div_div_eq_div_mul,
      Nat.mul_add_div (by decide : 0 < 10), Nat.div_eq_of_lt (hf 0 (by omega)), add_zero]
    exact sum_digits_div_mod s (fun i => f (i + 1)) (fun i hi => hf (i + 1) (by omega)) j (by omega)

private lemma digits_getElem_eq' (t : ℕ) :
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

private lemma pow_hundred_totient_modEq' {m : ℕ} (hm : 1 ≤ m) (hcop : Nat.Coprime m 10) :
    100 ^ (max (Nat.totient m) 1) ≡ 1 [MOD m] := by
  by_cases hm1 : m = 1
  · subst hm1; exact Nat.modEq_one
  · have htot_pos : 0 < Nat.totient m := Nat.totient_pos.mpr (by omega)
    rw [max_eq_left (by omega)]
    have h10 : Nat.Coprime 10 m := hcop.symm
    exact Nat.ModEq.pow_totient (by simpa using h10.mul_left h10)

private lemma exists_shift_modEq' {m a₀ u target : ℕ} (hm : 1 ≤ m) (hcop : Nat.Coprime m u) :
    ∃ t < m, (a₀ + t * u) % m = target % m := by
  let f : Fin m → Fin m := fun t => ⟨(a₀ + t.val * u) % m, Nat.mod_lt _ (by omega)⟩
  have hinj : Function.Injective f := by
    intro t₁ t₂ heq
    have hval : (a₀ + t₁.val * u) % m = (a₀ + t₂.val * u) % m := congrArg Fin.val heq
    apply Fin.ext
    wlog hle : t₁.val ≤ t₂.val generalizing t₁ t₂
    · exact (this heq.symm hval.symm (by omega)).symm
    have hme' : t₁.val * u ≡ t₂.val * u [MOD m] := Nat.ModEq.add_left_cancel' a₀ hval
    have hdvd : m ∣ (t₂.val - t₁.val) * u := by
      rw [Nat.sub_mul]
      exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right u hle)).mp hme'
    have hz : t₂.val - t₁.val = 0 := Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_right hdvd) (by omega)
    omega
  obtain ⟨t, ht⟩ := (Finite.injective_iff_surjective.mp hinj) ⟨target % m, Nat.mod_lt _ (by omega)⟩
  exact ⟨t.val, t.isLt, congrArg Fin.val ht⟩

private lemma mod_eq_of_coprime_modEq' {x r c m : ℕ} (hcop : Nat.Coprime c m)
    (hc : x ≡ r [MOD c]) (hm : x ≡ r [MOD m]) : x ≡ r [MOD c * m] := by
  wlog hle : r ≤ x generalizing x r
  · exact (this hc.symm hm.symm (by omega)).symm
  have hdvd_c : c ∣ x - r := (Nat.modEq_iff_dvd' hle).mp hc.symm
  have hdvd_m : m ∣ x - r := (Nat.modEq_iff_dvd' hle).mp hm.symm
  exact ((Nat.modEq_iff_dvd' hle).mpr (hcop.mul_dvd_of_dvd_of_dvd hdvd_c hdvd_m)).symm

private lemma sum_modEq_const' (m c : ℕ) (f : ℕ → ℕ) :
    ∀ t : ℕ, (∀ j < t, f j ≡ c [MOD m]) → ∑ j ∈ Finset.range t, f j ≡ t * c [MOD m]
  | 0, _ => by simp [Nat.ModEq]
  | s + 1, hf => by
    rw [Finset.sum_range_succ, Nat.add_mul, one_mul]
    exact (sum_modEq_const' m c f s (fun j hj => hf j (by omega))).add (hf s (by omega))

private lemma sum_base10_digits_eq' : ∀ s x : ℕ, x < 10 ^ s →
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
    rw [hstep, sum_base10_digits_eq' s (x / 10) hdiv_lt, add_comm]
    exact Nat.mod_add_div x 10

private lemma ofDigits_modEq_sum_mod_nine' : ∀ l : List ℕ, Nat.ofDigits 10 l ≡ l.sum [MOD 9]
  | [] => rfl
  | d :: t => by
    rw [Nat.ofDigits_cons, List.sum_cons]
    have h10 : 10 ≡ 1 [MOD 9] := by decide
    have hmul : 10 * Nat.ofDigits 10 t ≡ 1 * t.sum [MOD 9] :=
      h10.mul (ofDigits_modEq_sum_mod_nine' t)
    simpa [one_mul] using (Nat.ModEq.refl d).add hmul

/-- Master 1-to-1 CRT transfer theorem: for EVERY modulus `q ≥ 1` and residue `r < q`, there exist
explicit `L_suf ≥ 1` and `S_suf < 10 ^ L_suf` (depending only on `q` and `r`) such that for ALL
`n : ℕ`, `attainedModCount n L_suf S_suf ≤ attainedModAnyCount n q r + 21`. -/
theorem mod_any_transfer_from_pow10 {q r : ℕ} (hq : 1 ≤ q) (hr : r < q) :
    ∃ L_suf S_suf : ℕ, 1 ≤ L_suf ∧ S_suf < 10 ^ L_suf ∧
      ∀ n : ℕ, attainedModCount n L_suf S_suf ≤ attainedModAnyCount n q r + 21 := by
  obtain ⟨e2, e5, m, hm, hq_eq, hcop⟩ := factor_two_five' q hq
  let d := max e2 e5
  let P := max (Nat.totient m) 1
  have hP1 : 1 ≤ P := le_max_right _ _
  have hPmod : 100 ^ P ≡ 1 [MOD m] := pow_hundred_totient_modEq' hm hcop
  let B := 2 * P * m + 4
  let L_suf := B + d
  have hLsuf_ge : 4 ≤ L_suf := by dsimp [L_suf, B]; omega
  let r25 := r % 10 ^ d
  let w : ℕ → ℕ := fun t => (r25 / 10 ^ (d - 1 - t)) % 10
  let suf : ℕ → ℕ := fun t => if t < B then 5 else if t < L_suf then w (t - B) else 0
  have hsuf_lt : ∀ t < L_suf, suf t < 10 := by
    intro t ht; dsimp [suf]
    split_ifs with h1
    · decide
    · exact Nat.mod_lt _ (by decide)
  let S_suf := ∑ i ∈ Finset.range L_suf, suf (L_suf - 1 - i) * 10 ^ i
  have hS_lt : S_suf < 10 ^ L_suf :=
    sum_digits_lt_pow L_suf (fun i => suf (L_suf - 1 - i)) (fun i hi => hsuf_lt _ (by omega))
  have hS_ge : 5 * 10 ^ (L_suf - 1) ≤ S_suf := by
    have hmem : L_suf - 1 ∈ Finset.range L_suf := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun i => suf (L_suf - 1 - i) * 10 ^ i)
      (fun _ _ => Nat.zero_le _) hmem
    have h0 : suf (L_suf - 1 - (L_suf - 1)) = 5 := by
      simp [suf, B]
    rw [h0] at hle
    exact hle
  -- Local injective CRT step at any `k ≥ 20` with `10 ^ L_suf ≤ a (k + 1)` and `a (k + 1) % 10 ^ L_suf = S_suf`.
  have hlocal : ∀ k : ℕ, 20 ≤ k → 10 ^ L_suf ≤ a (k + 1) → a (k + 1) % 10 ^ L_suf = S_suf →
      ∃ x : ℕ, 1 ≤ x ∧ x < a (k + 1) ∧ x % q = r ∧
        (∃ i < k, a (i + 1) = x) ∧ x / 10 ^ L_suf = a (k + 1) / 10 ^ L_suf := by
    intro k hk20 hge_pow hmod_S
    have hroom : (W k).length < cut k := term_len_lt_cut (by omega)
    let L := (W k).length
    have hL_gt : L_suf < L := by
      have ha_ne : a (k + 1) ≠ 0 := by have := (step k).1.1; omega
      have hlen_dig : L = (Nat.digits 10 (a (k + 1))).length := by unfold L W word; simp
      have hlog := Nat.length_digits 10 (a (k + 1)) (by decide) ha_ne
      have hle_log : L_suf ≤ Nat.log 10 (a (k + 1)) := Nat.le_log_of_pow_le (by decide) hge_pow
      omega
    let o := L - L_suf
    have ho_pos : 1 ≤ o := by omega
    have ho_eq : o + L_suf = L := by omega
    have ho_get : ∀ s < L_suf, (W k).getD (o + s) 0 = suf s := by
      intro s hs
      have hidx_lt : o + s < (W k).length := by change o + s < L; omega
      have hrev_idx : L - 1 - (o + s) = L_suf - 1 - s := by omega
      have hdig_len : (Nat.digits 10 (a (k + 1))).length = L := by unfold L W word; simp
      rw [List.getD_eq_getElem _ _ hidx_lt]
      have hW_eq : (W k)[o + s]'hidx_lt =
          (Nat.digits 10 (a (k + 1)))[L_suf - 1 - s]'(by omega) := by
        have hlen_rev : o + s < (Nat.digits 10 (a (k + 1))).reverse.length := by
          simpa [W, word] using hidx_lt
        have h1 : (W k)[o + s]'hidx_lt = (Nat.digits 10 (a (k + 1))).reverse[o + s]'hlen_rev := rfl
        rw [h1, List.getElem_reverse]
        congr 1; omega
      rw [hW_eq, digits_getElem_eq' (L_suf - 1 - s) (a (k + 1)) (by omega)]
      have hdvd : 10 ^ (L_suf - 1 - s + 1) ∣ 10 ^ L_suf := Nat.pow_dvd_pow 10 (by omega)
      have hmod_small : a (k + 1) % 10 ^ (L_suf - 1 - s + 1) = S_suf % 10 ^ (L_suf - 1 - s + 1) := by
        rw [← Nat.mod_mod_of_dvd (a (k + 1)) hdvd, hmod_S]
      rw [← Nat.mod_mul_right_div_self, ← pow_succ, hmod_small, pow_succ, Nat.mod_mul_right_div_self]
      have hdm := sum_digits_div_mod L_suf (fun i => suf (L_suf - 1 - i))
        (fun i hi => hsuf_lt _ (by omega)) (L_suf - 1 - s) (by omega)
      have hsub : L_suf - 1 - (L_suf - 1 - s) = s := by omega
      rw [hsub] at hdm
      exact hdm
    let δ := if (cut k + o) % 2 = 1 then 0 else 1
    have hδ_le : δ ≤ 1 := by dsimp [δ]; split_ifs <;> omega
    let p_top := o + δ
    let p_j : ℕ → ℕ := fun j => o + δ + 2 + 2 * P * j
    have hp_top_lt : p_top < o + B := by dsimp [p_top, B]; omega
    have hp_j_lt : ∀ j < m, p_j j < o + B := by
      intro j hj; dsimp [p_j, B]
      have h1 : 2 * P * j + 2 * P ≤ 2 * P * m := by
        calc 2 * P * j + 2 * P = 2 * P * (j + 1) := by ring
          _ ≤ 2 * P * m := Nat.mul_le_mul_left _ (by omega)
      omega
    have hp_top_free : (cut k + p_top) % 2 = 1 := by dsimp [p_top, δ]; split_ifs <;> omega
    have hp_j_free : ∀ j, (cut k + p_j j) % 2 = 1 := fun j => by
      have hev : (2 * P * j) % 2 = 0 := by rw [mul_assoc]; exact Nat.mul_mod_right 2 (P * j)
      dsimp [p_j, δ]; split_ifs <;> omega
    have hp_top_dig : (W k).getD p_top 0 = 5 := by
      have h := ho_get δ (by dsimp [L_suf, B]; omega)
      dsimp [p_top]; rw [h]; dsimp [suf]; rw [if_pos (by dsimp [B]; omega)]
    have hp_j_dig : ∀ j < m, (W k).getD (p_j j) 0 = 5 := fun j hj => by
      have hltB : δ + 2 + 2 * P * j < B := by have := hp_j_lt j hj; dsimp [p_j] at this; omega
      have h := ho_get (δ + 2 + 2 * P * j) (by dsimp [L_suf]; omega)
      have hidx : o + (δ + 2 + 2 * P * j) = p_j j := by dsimp [p_j]; omega
      rw [hidx] at h; rw [h]; dsimp [suf]; rw [if_pos hltB]
    let E_top := L - 1 - p_top
    let E_j : ℕ → ℕ := fun j => L - 1 - p_j j
    let e_min := L - 1 - p_j (m - 1)
    have hE_top_le : E_top ≤ L_suf - 1 := by dsimp [E_top, p_top]; omega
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
      simpa using (Nat.ModEq.refl (10 ^ e_min)).mul (hPmod.pow (m - 1 - j))
    obtain ⟨t, ht_lt, ht_mod⟩ := exists_shift_modEq' (a₀ := a (k + 1)) (u := 10 ^ e_min)
      (target := r + 10 ^ E_top) hm (hcop.pow_right e_min)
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
      rw [h0, hnew_get 0 (by omega),
        if_neg (by dsimp [p_top]; omega), if_neg (by intro ⟨j, _, hj⟩; dsimp [p_j] at hj; omega)]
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
    have hE_inj : Set.InjOn E_j (Finset.range t) := by
      intro j₁ hj₁ j₂ hj₂ heq
      have h1 : j₁ < m := lt_of_lt_of_le (Finset.mem_range.mp hj₁) (le_of_lt ht_lt)
      have h2 : j₂ < m := lt_of_lt_of_le (Finset.mem_range.mp hj₂) (le_of_lt ht_lt)
      have hp1 := hp_j_lt j₁ h1; have hp2 := hp_j_lt j₂ h2
      have hp_eq : p_j j₁ = p_j j₂ := by dsimp [E_j] at heq; omega
      have hmul : 2 * P * j₁ = 2 * P * j₂ := by dsimp [p_j] at hp_eq; omega
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * P) hmul
    have hval_eq : x + 10 ^ E_top = a (k + 1) + ∑ j ∈ Finset.range t, 10 ^ (E_j j) := by
      have hrev_x : Nat.digits 10 x = newW.reverse := by
        have := congrArg List.reverse hwx; simpa [word] using this
      have hrev_a : Nat.digits 10 (a (k + 1)) = (W k).reverse := by simp [W, word]
      have hx_sum : x = ∑ i ∈ Finset.range L, newW.getD (L - 1 - i) 0 * 10 ^ i := by
        have h1 := ofDigits_eq_sum' (Nat.digits 10 x)
        rw [Nat.ofDigits_digits, hrev_x, List.length_reverse, hnew_len] at h1
        rw [h1]; apply Finset.sum_congr rfl; intro i hi
        have hiL : i < L := Finset.mem_range.mp hi
        congr 1
        rw [List.getD_eq_getElem _ _ (by rw [List.length_reverse, hnew_len]; exact hiL),
          List.getElem_reverse, List.getD_eq_getElem _ _ (by rw [hnew_len]; omega)]
        congr 1; omega
      have ha_sum : a (k + 1) = ∑ i ∈ Finset.range L, (W k).getD (L - 1 - i) 0 * 10 ^ i := by
        have h1 := ofDigits_eq_sum' (Nat.digits 10 (a (k + 1)))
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
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; ring
        rw [hsplit]; congr 1
        have hsingle : ∑ i ∈ Finset.range L, (if i = E_top then 1 else 0) * 10 ^ i =
            ∑ i ∈ Finset.range L, if i = E_top then 10 ^ E_top else 0 := by
          apply Finset.sum_congr rfl; intro i _; split_ifs with h <;> simp [h]
        rw [hsingle, Finset.sum_ite_eq' (Finset.range L) E_top, if_pos hE_top_in]
      have hadd_j : a (k + 1) + ∑ j ∈ Finset.range t, 10 ^ (E_j j) =
          ∑ i ∈ Finset.range L,
            ((W k).getD (L - 1 - i) 0 + if ∃ j < t, i = E_j j then 1 else 0) * 10 ^ i := by
        rw [ha_sum]
        have hsplit : ∑ i ∈ Finset.range L,
              ((W k).getD (L - 1 - i) 0 + if ∃ j < t, i = E_j j then 1 else 0) * 10 ^ i =
            (∑ i ∈ Finset.range L, (W k).getD (L - 1 - i) 0 * 10 ^ i) +
            ∑ i ∈ Finset.range L, (if ∃ j < t, i = E_j j then 1 else 0) * 10 ^ i := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; ring
        rw [hsplit]; congr 1
        have hfilt : ∑ i ∈ Finset.range L, (if ∃ j < t, i = E_j j then 1 else 0) * 10 ^ i =
            ∑ i ∈ (Finset.range L).filter (fun i => ∃ j < t, i = E_j j), 10 ^ i := by
          rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp
        rw [hfilt]
        have heq_set : (Finset.range L).filter (fun i => ∃ j < t, i = E_j j) =
            (Finset.range t).image E_j := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
          constructor
          · rintro ⟨_, j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
          · rintro ⟨j, hj, rfl⟩
            have hpj := hp_j_lt j (lt_of_lt_of_le hj (le_of_lt ht_lt))
            exact ⟨by dsimp [E_j, p_j]; omega, j, hj, rfl⟩
        rw [heq_set, Finset.sum_image hE_inj]
      rw [hadd_top, hadd_j]
      apply Finset.sum_congr rfl; intro i hi
      have hiL : i < L := Finset.mem_range.mp hi
      congr 1; rw [hnew_get (L - 1 - i) (by omega)]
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
        · obtain ⟨j, hj, heq⟩ := hiff_j.mpr hex
          rw [if_pos ⟨j, hj, heq⟩, if_pos hex, heq, hp_j_dig j (lt_of_lt_of_le hj (le_of_lt ht_lt))]
        · rw [if_neg (fun h => hex (hiff_j.mp h)), if_neg hex]
    have hsum_lt : ∑ j ∈ Finset.range t, 10 ^ (E_j j) < 10 ^ E_top := by
      have hsub : (Finset.range t).image E_j ⊆ Finset.range E_top := by
        intro e he; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
        have hpj := hp_j_lt j (lt_of_lt_of_le (Finset.mem_range.mp hj) (le_of_lt ht_lt))
        exact Finset.mem_range.mpr (by dsimp [E_j, E_top, p_j, p_top]; omega)
      calc ∑ j ∈ Finset.range t, 10 ^ (E_j j)
          = ∑ e ∈ (Finset.range t).image E_j, 10 ^ e := (Finset.sum_image hE_inj).symm
        _ ≤ ∑ e ∈ Finset.range E_top, 10 ^ e := Finset.sum_le_sum_of_subset hsub
        _ < 10 ^ E_top := sum_pow_ten_lt' E_top
    have hx_lt : x < a (k + 1) := by omega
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
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (earlier hx_pos hfits hx_lt)
    have hi_lt : i < k := by rwa [terms_length] at hi
    have ha_eq : a (i + 1) = x := by
      have eq := terms_getD_eq_a (n := i + 1) (N := k) (by omega) hi_lt
      rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi, he] at eq
      exact eq.symm
    -- Exact `x % q = r` via CRT.
    have hsum_mod : ∑ j ∈ Finset.range t, 10 ^ (E_j j) ≡ t * 10 ^ e_min [MOD m] :=
      sum_modEq_const' m (10 ^ e_min) (fun j => 10 ^ (E_j j)) t
        (fun j hj => hE_j_mod j (lt_of_lt_of_le hj (le_of_lt ht_lt)))
    have hme_m : x ≡ r [MOD m] := by
      have h1 : x + 10 ^ E_top ≡ a (k + 1) + t * 10 ^ e_min [MOD m] := by
        rw [hval_eq]; exact (Nat.ModEq.refl _).add hsum_mod
      exact Nat.ModEq.add_right_cancel' (10 ^ E_top) (h1.trans ht_mod)
    have hdvd_d_top : 10 ^ d ∣ 10 ^ E_top := Nat.pow_dvd_pow 10 (by dsimp [E_top, p_top, L_suf, B]; omega)
    have hdvd_d_sum : 10 ^ d ∣ ∑ j ∈ Finset.range t, 10 ^ (E_j j) := by
      apply Finset.dvd_sum; intro j hj
      have hpj := hp_j_lt j (lt_of_lt_of_le (Finset.mem_range.mp hj) (le_of_lt ht_lt))
      exact Nat.pow_dvd_pow 10 (by dsimp [E_j, L_suf]; omega)
    have hmod_10d : x % 10 ^ d = r % 10 ^ d := by
      have hme1 : x ≡ a (k + 1) [MOD 10 ^ d] := by
        have h1 : x + 10 ^ E_top ≡ x + 0 [MOD 10 ^ d] :=
          (Nat.ModEq.refl x).add (Nat.modEq_zero_iff_dvd.mpr hdvd_d_top)
        have h2 : a (k + 1) + ∑ j ∈ Finset.range t, 10 ^ (E_j j) ≡ a (k + 1) + 0 [MOD 10 ^ d] :=
          (Nat.ModEq.refl _).add (Nat.modEq_zero_iff_dvd.mpr hdvd_d_sum)
        rw [add_zero] at h1 h2
        exact h1.symm.trans (hval_eq ▸ h2)
      have hme_full : a (k + 1) ≡ S_suf [MOD 10 ^ L_suf] := by
        change a (k + 1) % 10 ^ L_suf = S_suf % 10 ^ L_suf
        rw [hmod_S, Nat.mod_eq_of_lt hS_lt]
      have hme2 : a (k + 1) ≡ S_suf [MOD 10 ^ d] :=
        Nat.ModEq.of_dvd (Nat.pow_dvd_pow 10 (by dsimp [L_suf]; omega)) hme_full
      have hS_mod_d : S_suf % 10 ^ d = r % 10 ^ d := by
        have hdecomp : S_suf =
            (∑ i ∈ Finset.range d, suf (L_suf - 1 - i) * 10 ^ i) +
            ∑ i ∈ Finset.Ico d L_suf, suf (L_suf - 1 - i) * 10 ^ i := by
          dsimp [S_suf]; rw [← Finset.sum_range_add_sum_Ico (m := d) _ (by dsimp [L_suf]; omega)]
        have hdvd_hi : 10 ^ d ∣ ∑ i ∈ Finset.Ico d L_suf, suf (L_suf - 1 - i) * 10 ^ i := by
          apply Finset.dvd_sum; intro i hi
          exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 10 (Finset.mem_Ico.mp hi).1) _
        obtain ⟨q_hi, hq_hi⟩ := hdvd_hi
        rw [hdecomp, hq_hi, Nat.add_mul_mod_self_left]
        have hlow : ∑ i ∈ Finset.range d, suf (L_suf - 1 - i) * 10 ^ i = r25 := by
          have hcongr : ∑ i ∈ Finset.range d, suf (L_suf - 1 - i) * 10 ^ i =
              ∑ i ∈ Finset.range d, ((r25 / 10 ^ i) % 10) * 10 ^ i := by
            apply Finset.sum_congr rfl; intro i hi
            have hid : i < d := Finset.mem_range.mp hi
            dsimp [suf]
            rw [if_neg (by dsimp [L_suf]; omega), if_pos (by dsimp [L_suf]; omega)]
            dsimp [w]; rw [show d - 1 - (L_suf - 1 - i - B) = i by dsimp [L_suf]; omega]
          rw [hcongr]
          exact sum_base10_digits_eq' d r25 (Nat.mod_lt r (by positivity))
        rw [hlow, Nat.mod_eq_of_lt (Nat.mod_lt r (by positivity))]
      exact (hme1.trans hme2).trans hS_mod_d
    have hdvd_25 : 2 ^ e2 * 5 ^ e5 ∣ 10 ^ d := by
      rw [show 10 ^ d = 2 ^ d * 5 ^ d by rw [show (10 : ℕ) = 2 * 5 by decide, mul_pow]]
      exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 (le_max_left _ _)) (Nat.pow_dvd_pow 5 (le_max_right _ _))
    have hcop_25 : Nat.Coprime (2 ^ e2 * 5 ^ e5) m := by
      have h10 : Nat.Coprime (2 * 5) m := by simpa using hcop.symm
      exact ((Nat.coprime_mul_iff_left.mp h10).1.pow_left e2).mul_left
        ((Nat.coprime_mul_iff_left.mp h10).2.pow_left e5)
    have hx_mod_q : x % q = r := by
      have hme_q : x ≡ r [MOD q] := by
        rw [hq_eq]
        exact mod_eq_of_coprime_modEq' hcop_25 (Nat.ModEq.of_dvd hdvd_25 hmod_10d) hme_m
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hr] at hme_q
    -- Exact zero-borrow quotient preservation: `x / 10 ^ L_suf = a (k + 1) / 10 ^ L_suf`!
    have hx_div_eq : x / 10 ^ L_suf = a (k + 1) / 10 ^ L_suf := by
      have hE_pow : 10 ^ E_top ≤ S_suf :=
        (Nat.pow_le_pow_right (by decide : 1 ≤ 10) hE_top_le).trans (by omega)
      have ha_split : a (k + 1) = 10 ^ L_suf * (a (k + 1) / 10 ^ L_suf) + S_suf := by
        rw [← hmod_S]; exact (Nat.div_add_mod (a (k + 1)) (10 ^ L_suf)).symm
      let rem := S_suf - 10 ^ E_top + ∑ j ∈ Finset.range t, 10 ^ (E_j j)
      have hrem_lt : rem < 10 ^ L_suf := by dsimp [rem]; omega
      have hx_eq_split : x = 10 ^ L_suf * (a (k + 1) / 10 ^ L_suf) + rem := by
        dsimp [rem]; omega
      rw [hx_eq_split, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hrem_lt, add_zero]
    exact ⟨x, hx_pos, hx_lt, hx_mod_q, ⟨i, hi_lt, ha_eq⟩, hx_div_eq⟩
  refine ⟨L_suf, S_suf, by omega, hS_lt, fun n => ?_⟩
  let A_suf := (Finset.range (10 ^ n)).filter fun y =>
    1 ≤ y ∧ y % 10 ^ L_suf = S_suf ∧ ∃ i : ℕ, 1 ≤ i ∧ a i = y
  let A_good := A_suf.filter fun y =>
    10 ^ L_suf ≤ y ∧ ∃ k : ℕ, 20 ≤ k ∧ a (k + 1) = y
  let A_bad := A_suf.filter fun y =>
    ¬(10 ^ L_suf ≤ y ∧ ∃ k : ℕ, 20 ≤ k ∧ a (k + 1) = y)
  have hpart : A_suf.card = A_good.card + A_bad.card := by
    have hdisj : Disjoint A_good A_bad :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : A_good ∪ A_bad = A_suf := by
      ext y; simp only [A_good, A_bad, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun hy =>
        (em _).elim (fun h => Or.inl ⟨hy, h⟩) (fun h => Or.inr ⟨hy, h⟩)⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hbad_le : A_bad.card ≤ 21 := by
    let E_bad : Finset ℕ := {S_suf} ∪ ((Finset.range 20).image fun k => a (k + 1))
    have hsub : A_bad ⊆ E_bad := by
      intro y hy
      dsimp only [A_bad] at hy
      rw [Finset.mem_filter] at hy
      dsimp only [A_suf] at hy
      rw [Finset.mem_filter] at hy
      obtain ⟨⟨_, _, hy_mod, ⟨i, hi, hai⟩⟩, hnot⟩ := hy
      by_cases hy_small : y < 10 ^ L_suf
      · have hyS : y = S_suf := by rwa [Nat.mod_eq_of_lt hy_small] at hy_mod
        exact Finset.mem_union_left _ (Finset.mem_singleton.mpr hyS)
      · have hy_ge : 10 ^ L_suf ≤ y := by omega
        obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        have hk_lt : k < 20 := by
          by_contra hk20; exact hnot ⟨hy_ge, k, by omega, hai⟩
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk_lt, hai⟩)
    calc A_bad.card ≤ E_bad.card := Finset.card_le_card hsub
      _ ≤ ({S_suf} : Finset ℕ).card + ((Finset.range 20).image fun k => a (k + 1)).card :=
          Finset.card_union_le _ _
      _ ≤ 1 + 20 := Nat.add_le_add (by simp) (Finset.card_image_le.trans (by simp))
      _ = 21 := by decide
  have hex_good : ∀ y ∈ A_good,
      ∃ x : ℕ, (x ∈ (Finset.range (10 ^ n)).filter fun x =>
          1 ≤ x ∧ x % q = r ∧ ∃ i : ℕ, 1 ≤ i ∧ a i = x) ∧
        x / 10 ^ L_suf = y / 10 ^ L_suf := by
    intro y hy
    dsimp only [A_good] at hy
    rw [Finset.mem_filter] at hy
    dsimp only [A_suf] at hy
    rw [Finset.mem_filter, Finset.mem_range] at hy
    obtain ⟨⟨hy_lt, _, hy_mod, _⟩, hy_ge, k, hk20, rfl⟩ := hy
    obtain ⟨x, hx1, hx_lt, hx_mod, ⟨i, _, hai⟩, hx_div⟩ := hlocal k hk20 hy_ge hy_mod
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans hx_lt hy_lt),
      hx1, hx_mod, i + 1, by omega, hai⟩, hx_div⟩
  let Φ : ℕ → ℕ := fun y => if h : y ∈ A_good then (hex_good y h).choose else 0
  have hΦ_mem : ∀ y ∈ A_good, Φ y ∈ (Finset.range (10 ^ n)).filter fun x =>
      1 ≤ x ∧ x % q = r ∧ ∃ i : ℕ, 1 ≤ i ∧ a i = x := by
    intro y hy; dsimp [Φ]; rw [dif_pos hy]; exact (hex_good y hy).choose_spec.1
  have hΦ_inj : Set.InjOn Φ A_good := by
    intro y₁ hy₁ y₂ hy₂ heq
    have hdiv1 : Φ y₁ / 10 ^ L_suf = y₁ / 10 ^ L_suf := by
      dsimp [Φ]; rw [dif_pos (Finset.mem_coe.mp hy₁)]; exact (hex_good y₁ hy₁).choose_spec.2
    have hdiv2 : Φ y₂ / 10 ^ L_suf = y₂ / 10 ^ L_suf := by
      dsimp [Φ]; rw [dif_pos (Finset.mem_coe.mp hy₂)]; exact (hex_good y₂ hy₂).choose_spec.2
    have hdiv_eq : y₁ / 10 ^ L_suf = y₂ / 10 ^ L_suf := by rw [← hdiv1, heq, hdiv2]
    have hmod1 : y₁ % 10 ^ L_suf = S_suf := (Finset.mem_filter.mp (Finset.mem_filter.mp hy₁).1).2.2.1
    have hmod2 : y₂ % 10 ^ L_suf = S_suf := (Finset.mem_filter.mp (Finset.mem_filter.mp hy₂).1).2.2.1
    rw [← Nat.div_add_mod y₁ (10 ^ L_suf), ← Nat.div_add_mod y₂ (10 ^ L_suf), hdiv_eq, hmod1, hmod2]
  have hgood_le : A_good.card ≤ attainedModAnyCount n q r :=
    Finset.card_le_card_of_injOn Φ hΦ_mem hΦ_inj
  change A_suf.card ≤ attainedModAnyCount n q r + 21
  omega

/-- Unconditional polynomial-denominator density in EVERY arithmetic progression `r (mod q)`:
for every `q ≥ 1` and `r < q`, there exist `C ≥ 1, E, N₀` such that for all `n ≥ N₀`,
`10 ^ n ≤ C * n ^ E * attainedModAnyCount n q r`. -/
theorem mod_any_dense_poly {q r : ℕ} (hq : 1 ≤ q) (hr : r < q) :
    ∃ C E N₀ : ℕ, 1 ≤ C ∧ ∀ n ≥ N₀,
      10 ^ n ≤ C * n ^ E * attainedModAnyCount n q r := by
  obtain ⟨L_suf, S_suf, hL1, hS_lt, htrans⟩ := mod_any_transfer_from_pow10 hq hr
  let s_suf := (L_suf + 1) / 2
  let E₁ := 8 * s_suf * 10 ^ s_suf + 1
  let C₁ := 1000000 * 10000 ^ (8 * s_suf * 10 ^ s_suf)
  have hC₁ : 1 ≤ C₁ := Nat.mul_pos (by decide) (by positivity)
  obtain ⟨N₁, hpoly⟩ := residue_class_dense_poly hL1 hS_lt
  -- Choose `N₂` so that for all `n ≥ N₂`, `42 * C₁ * n ^ E₁ ≤ 10 ^ n` (so `attainedModCount ≥ 42`,
  -- hence `attainedModCount ≤ 2 * attainedModAnyCount`).
  have htend : Filter.Tendsto (fun n : ℕ => (42 * (C₁ : ℝ) * (n : ℝ) ^ E₁) / (10 : ℝ) ^ n)
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) ^ E₁) / (10 : ℝ) ^ n) Filter.atTop (nhds 0) := by
      have h := tendsto_pow_const_div_const_pow_of_one_lt E₁ (by norm_num : (1 : ℝ) < 10)
      exact h
    have hmul := h0.const_mul (42 * (C₁ : ℝ))
    rw [mul_zero] at hmul
    refine hmul.congr fun n => ?_; ring
  obtain ⟨N₂, hN₂⟩ := (Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))))
  refine ⟨2 * C₁, E₁, max (max N₁ N₂) 1, by omega, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hbd : 10 ^ n ≤ C₁ * n ^ E₁ * attainedModCount n L_suf S_suf := hpoly n hn1
  have htr := htrans n
  have hsmall : 42 * C₁ * n ^ E₁ ≤ 10 ^ n := by
    have hlt := hN₂ n hn2
    have hpos : (0 : ℝ) < (10 : ℝ) ^ n := by positivity
    rw [div_lt_iff₀ hpos, one_mul] at hlt
    have hle : (42 * C₁ * n ^ E₁ : ℝ) ≤ (10 ^ n : ℝ) := by linarith
    exact_mod_cast hle
  have h2_le : attainedModCount n L_suf S_suf ≤ 2 * attainedModAnyCount n q r := by
    have hge42 : 42 ≤ attainedModCount n L_suf S_suf := by
      by_contra hlt
      have hle41 : attainedModCount n L_suf S_suf ≤ 41 := by omega
      have hmul : C₁ * n ^ E₁ * attainedModCount n L_suf S_suf ≤ C₁ * n ^ E₁ * 41 :=
        Nat.mul_le_mul_left _ hle41
      have hpos_cn : 1 ≤ C₁ * n ^ E₁ := by
        have hn_pos : 1 ≤ n := le_trans (le_max_right _ _) hn
        have : 1 ≤ n ^ E₁ := Nat.one_le_pow _ _ hn_pos
        exact Nat.mul_pos hC₁ this
      nlinarith
    omega
  calc 10 ^ n ≤ C₁ * n ^ E₁ * attainedModCount n L_suf S_suf := hbd
    _ ≤ C₁ * n ^ E₁ * (2 * attainedModAnyCount n q r) := Nat.mul_le_mul_left _ h2_le
    _ = 2 * C₁ * n ^ E₁ * attainedModAnyCount n q r := by ring

/-- Exact logarithmic density `1` in EVERY arithmetic progression `r (mod q)` for every `q ≥ 1`
and every `r < q`. -/
theorem mod_any_log_density_one {q r : ℕ} (hq : 1 ≤ q) (hr : r < q) :
    Filter.Tendsto (fun n : ℕ => Real.logb 10 (attainedModAnyCount n q r : ℝ) / (n : ℝ))
      Filter.atTop (nhds 1) := by
  obtain ⟨C, E, N₀, hC, hpoly⟩ := mod_any_dense_poly hq hr
  have hpoly_zero : Filter.Tendsto
      (fun n : ℕ => (Real.logb 10 (C : ℝ) + (E : ℝ) * Real.logb 10 (n : ℝ)) / (n : ℝ))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => Real.logb 10 (C : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hlog_div : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
      have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
      exact (by simpa using h : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0)).comp
        tendsto_natCast_atTop_atTop
    have h2 : Filter.Tendsto (fun n : ℕ => (E : ℝ) * Real.logb 10 (n : ℝ) / (n : ℝ))
        Filter.atTop (nhds 0) := by
      have hm := (hlog_div.div_const (Real.log 10)).const_mul (E : ℝ)
      rw [zero_div, mul_zero] at hm
      refine hm.congr fun n => ?_; rw [Real.logb]; ring
    simpa [add_div] using h1.add h2
  have hlo : Filter.Tendsto
      (fun n : ℕ => 1 - (Real.logb 10 (C : ℝ) + (E : ℝ) * Real.logb 10 (n : ℝ)) / (n : ℝ))
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hpoly_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (max N₀ 1)] with n hn
    have hnN : N₀ ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
    have hbd := hpoly n hnN
    have hA_pos : 0 < attainedModAnyCount n q r := by
      by_contra h0; have : attainedModAnyCount n q r = 0 := by omega
      rw [this, mul_zero] at hbd
      have : 1 ≤ 10 ^ n := Nat.one_le_pow _ _ (by decide); omega
    have hA_posR : (0 : ℝ) < (attainedModAnyCount n q r : ℝ) := by exact_mod_cast hA_pos
    have hbdR : (10 : ℝ) ^ n ≤ (C : ℝ) * (n : ℝ) ^ E * (attainedModAnyCount n q r : ℝ) := by
      exact_mod_cast hbd
    have hlg := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 10) (by positivity) hbdR
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 10), mul_one,
      Real.logb_mul (by positivity) hA_posR.ne',
      Real.logb_mul hC_pos.ne' (by positivity), Real.logb_pow] at hlg
    rw [le_div_iff₀ hn_pos]
    have hmul : (1 - (Real.logb 10 (C : ℝ) + (E : ℝ) * Real.logb 10 (n : ℝ)) / (n : ℝ)) * (n : ℝ) =
        (n : ℝ) - Real.logb 10 (C : ℝ) - (E : ℝ) * Real.logb 10 (n : ℝ) := by
      field_simp [hn_pos.ne']; ring
    rw [hmul]; linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hle : attainedModAnyCount n q r ≤ 10 ^ n := by
      unfold attainedModAnyCount
      exact (Finset.card_filter_le _ _).trans (by simp)
    by_cases h0 : attainedModAnyCount n q r = 0
    · rw [h0, Nat.cast_zero, Real.logb_zero, zero_div]; norm_num
    · have hA_posR : (0 : ℝ) < (attainedModAnyCount n q r : ℝ) :=
        by exact_mod_cast (Nat.pos_of_ne_zero h0)
      have hlg := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 10) hA_posR
        (by exact_mod_cast hle : (attainedModAnyCount n q r : ℝ) ≤ (10 : ℝ) ^ n)
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 10), mul_one] at hlg
      exact (div_le_iff₀ hn_pos).mpr (by linarith)

/-- Every divisibility class `q ∣ x` (`q ≥ 1`) has attained logarithmic density `1` in A303462. -/
theorem multiples_log_density_one {q : ℕ} (hq : 1 ≤ q) :
    Filter.Tendsto
      (fun n : ℕ => Real.logb 10 ((((Finset.range (10 ^ n)).filter fun x =>
        1 ≤ x ∧ q ∣ x ∧ ∃ i : ℕ, 1 ≤ i ∧ a i = x).card : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (nhds 1) := by
  have h := mod_any_log_density_one hq (r := 0) (by omega)
  refine h.congr fun n => ?_
  have hset : ((Finset.range (10 ^ n)).filter fun x => 1 ≤ x ∧ x % q = 0 ∧ ∃ i : ℕ, 1 ≤ i ∧ a i = x) =
      ((Finset.range (10 ^ n)).filter fun x => 1 ≤ x ∧ q ∣ x ∧ ∃ i : ℕ, 1 ≤ i ∧ a i = x) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range, Nat.dvd_iff_mod_eq_zero]
  simp only [attainedModAnyCount, hset]

/-- For every `q ≥ 1`, the attained integers coprime to `q` have logarithmic density `1` in A303462. -/
theorem coprime_log_density_one {q : ℕ} (hq : 1 ≤ q) :
    Filter.Tendsto
      (fun n : ℕ => Real.logb 10 ((((Finset.range (10 ^ n)).filter fun x =>
        1 ≤ x ∧ Nat.Coprime x q ∧ ∃ i : ℕ, 1 ≤ i ∧ a i = x).card : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (nhds 1) := by
  let r := if q = 1 then 0 else 1
  have hr : r < q := by dsimp [r]; split_ifs <;> omega
  have hlo := mod_any_log_density_one hq hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsub : ((Finset.range (10 ^ n)).filter fun x => 1 ≤ x ∧ x % q = r ∧ ∃ i : ℕ, 1 ≤ i ∧ a i = x) ⊆
        ((Finset.range (10 ^ n)).filter fun x => 1 ≤ x ∧ Nat.Coprime x q ∧ ∃ i : ℕ, 1 ≤ i ∧ a i = x) := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨hx.1, hx.2.1, ?_, hx.2.2.2⟩
      by_cases hq1 : q = 1
      · subst hq1; exact Nat.coprime_one_right x
      · have hmod1 : x % q = 1 := by dsimp [r] at hx; rw [if_neg hq1] at hx; exact hx.2.2.1
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod1]; simp
    have hcard : attainedModAnyCount n q r ≤
        ((Finset.range (10 ^ n)).filter fun x =>
          1 ≤ x ∧ Nat.Coprime x q ∧ ∃ i : ℕ, 1 ≤ i ∧ a i = x).card := Finset.card_le_card hsub
    by_cases h0 : attainedModAnyCount n q r = 0
    · rw [h0, Nat.cast_zero, Real.logb_zero, zero_div]
      apply div_nonneg _ hn_pos.le
      by_cases h1 : ((Finset.range (10 ^ n)).filter fun x =>
          1 ≤ x ∧ Nat.Coprime x q ∧ ∃ i : ℕ, 1 ≤ i ∧ a i = x).card = 0
      · rw [h1, Nat.cast_zero, Real.logb_zero]
      · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.pos_of_ne_zero h1)
    · apply div_le_div_of_nonneg_right _ hn_pos.le
      exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 10)
        (by exact_mod_cast Nat.pos_of_ne_zero h0) (by exact_mod_cast hcard)
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hle : ((Finset.range (10 ^ n)).filter fun x =>
        1 ≤ x ∧ Nat.Coprime x q ∧ ∃ i : ℕ, 1 ≤ i ∧ a i = x).card ≤ 10 ^ n :=
      (Finset.card_filter_le _ _).trans (by simp)
    by_cases h0 : ((Finset.range (10 ^ n)).filter fun x =>
        1 ≤ x ∧ Nat.Coprime x q ∧ ∃ i : ℕ, 1 ≤ i ∧ a i = x).card = 0
    · rw [h0, Nat.cast_zero, Real.logb_zero, zero_div]; norm_num
    · have hlg := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 10)
        (by exact_mod_cast Nat.pos_of_ne_zero h0 : (0 : ℝ) < ((((Finset.range (10 ^ n)).filter fun x =>
          1 ≤ x ∧ Nat.Coprime x q ∧ ∃ i : ℕ, 1 ≤ i ∧ a i = x).card : ℕ) : ℝ))
        (by exact_mod_cast hle : ((((Finset.range (10 ^ n)).filter fun x =>
          1 ≤ x ∧ Nat.Coprime x q ∧ ∃ i : ℕ, 1 ≤ i ∧ a i = x).card : ℕ) : ℝ) ≤ (10 : ℝ) ^ n)
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 10), mul_one] at hlg
      exact (div_le_iff₀ hn_pos).mpr (by linarith)

/-- Every decimal digit-sum class `(Nat.digits 10 x).sum % 9 = r` (`r < 9`) has attained
logarithmic density `1` in OEIS A303462. -/
theorem digit_sum_mod_nine_log_density_one {r : ℕ} (hr : r < 9) :
    Filter.Tendsto
      (fun n : ℕ => Real.logb 10 ((((Finset.range (10 ^ n)).filter fun x =>
        1 ≤ x ∧ (Nat.digits 10 x).sum % 9 = r ∧ ∃ i : ℕ, 1 ≤ i ∧ a i = x).card : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (nhds 1) := by
  have h := mod_any_log_density_one (q := 9) (by decide) hr
  refine h.congr fun n => ?_
  have hset : ((Finset.range (10 ^ n)).filter fun x => 1 ≤ x ∧ x % 9 = r ∧ ∃ i : ℕ, 1 ≤ i ∧ a i = x) =
      ((Finset.range (10 ^ n)).filter fun x => 1 ≤ x ∧ (Nat.digits 10 x).sum % 9 = r ∧ ∃ i : ℕ, 1 ≤ i ∧ a i = x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    have h9 : (Nat.digits 10 x).sum % 9 = x % 9 := by
      have h1 := ofDigits_modEq_sum_mod_nine' (Nat.digits 10 x)
      rw [Nat.ofDigits_digits] at h1
      exact h1.symm
    rw [h9]
  simp only [attainedModAnyCount, hset]

end
end Suffix303

#print axioms Suffix303.mod_any_transfer_from_pow10
#print axioms Suffix303.mod_any_dense_poly
#print axioms Suffix303.mod_any_log_density_one
#print axioms Suffix303.multiples_log_density_one
#print axioms Suffix303.coprime_log_density_one
#print axioms Suffix303.digit_sum_mod_nine_log_density_one
