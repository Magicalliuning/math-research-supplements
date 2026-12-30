import OMAReductions.R_oeis_a303462_R1
import Mathlib

-- Reduction oeis-a303462.R1.H2.R6 of step oeis-a303462.R1.H2
-- Credit: @Magicalliuning (Liuning Peng), with Gemini 4 Neon
-- Source: https://oeis.org/A303462

/-!
Single-modulus arithmetic-progression shell-density dichotomy for OEIS A303462 (`R1.H2`).

Strictly generalizes the full-shell density dichotomy (`R1.H2.R4`): upper decimal-shell density `1`
within ANY SINGLE congruence class `{x ≡ r (mod q)}` (`q ≥ 1`, `r < q` — for instance, even
integers `q = 2, r = 0` or multiples of `10`) already forces full surjectivity of `a` over ALL
positive integers.

* `H1` (unconditionally provable from Benford prefix-cone exclusion): if `m ≥ 1` (`d` decimal
  digits) is missing from `a`, then for every modulus `q ≥ 1`, residue `r < q`, and extension
  depth `t ≥ 1`, at least `9 * 10^(t - 1) / q` integers `x ≡ r (mod q)` in the `(d + t)`-digit
  shell `[10^(d + t - 1), 10^(d + t))` are missing from `a`.
* `H2` (single-progression upper shell density `1`): there exist `q ≥ 1` and `r < q` such that
  for every integer precision `K ≥ 1` and threshold `N`, some shell `n ≥ N` has fewer than a
  `1 / K` fraction of its `n`-digit integers `≡ r (mod q)` missing from `a`.
-/

namespace OMA.R_oeis_a303462_R1_H2_R6

open OMA.S_oeis_a303462
open scoped Classical

def H1 : Prop :=
  ∀ m q r t : ℕ, 1 ≤ m → (∀ i ≥ 1, a i ≠ m) → 1 ≤ q → r < q → 1 ≤ t →
    9 * 10 ^ (t - 1) / q ≤
      ((Finset.Ico (10 ^ ((Nat.digits 10 m).length + t - 1))
                   (10 ^ ((Nat.digits 10 m).length + t))).filter
        fun x => x % q = r ∧ ∀ i ≥ 1, a i ≠ x).card

def H2 : Prop :=
  ∃ q r : ℕ, 1 ≤ q ∧ r < q ∧
    ∀ K N : ℕ, 1 ≤ K →
      ∃ n ≥ N,
        K * ((Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter
          fun x => x % q = r ∧ ∀ i ≥ 1, a i ≠ x).card <
        ((Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter fun x => x % q = r).card

lemma lt_ten_pow : ∀ k : ℕ, k < 10 ^ k
  | 0 => by decide
  | k + 1 => by
    have ih := lt_ten_pow k
    rw [pow_succ]
    omega

private lemma ap_card_Ico_le (A L q r : ℕ) (hq : 1 ≤ q) :
    ((Finset.Ico A (A + L)).filter fun x => x % q = r).card ≤ L / q + 1 := by
  have hmaps : ∀ x ∈ (Finset.Ico A (A + L)).filter (fun x => x % q = r),
      (x - A) / q ∈ Finset.range (L / q + 1) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_Ico] at hx
    rw [Finset.mem_range]
    have hlt : x - A < L := by omega
    have hdiv : (x - A) / q ≤ L / q := Nat.div_le_div_right hlt.le
    omega
  have hinj : Set.InjOn (fun x => (x - A) / q)
      (((Finset.Ico A (A + L)).filter fun x => x % q = r) : Set ℕ) := by
    intro x hx y hy hdiv
    dsimp only at hdiv
    wlog hle : x ≤ y generalizing x y
    · exact (this hy hx hdiv.symm (by omega)).symm
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hx hy
    have hq_pos : 0 < q := by omega
    have hxm : x - A = q * ((x - A) / q) + (x - A) % q := (Nat.div_add_mod (x - A) q).symm
    have hym : y - A = q * ((y - A) / q) + (y - A) % q := (Nat.div_add_mod (y - A) q).symm
    rw [hdiv] at hxm
    have hux : (x - A) % q < q := Nat.mod_lt _ hq_pos
    have huy : (y - A) % q < q := Nat.mod_lt _ hq_pos
    have hdiff_lt : y - x < q := by omega
    have hmod_eq : (x + (y - x)) % q = x % q := by
      rw [Nat.add_sub_of_le hle, hy.2, hx.2]
    have hx_mod_lt : x % q < q := Nat.mod_lt x hq_pos
    rw [Nat.add_mod, Nat.mod_eq_of_lt hdiff_lt] at hmod_eq
    by_cases hsum : x % q + (y - x) < q
    · rw [Nat.mod_eq_of_lt hsum] at hmod_eq; omega
    · rw [Nat.mod_eq_sub_mod (by omega : q ≤ x % q + (y - x)),
        Nat.mod_eq_of_lt (by omega)] at hmod_eq; omega
  have hle := Finset.card_le_card_of_injOn (fun x => (x - A) / q) hmaps hinj
  simpa using hle

theorem main : H1 → H2 → OMA.R_oeis_a303462_R1.H2 := by
  intro h1 h2 m hm
  by_contra hmiss
  push Not at hmiss
  obtain ⟨q, r, hq, hr, hdens⟩ := h2
  let d := (Nat.digits 10 m).length
  have hd_pos : 1 ≤ d :=
    List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))
  let K := 20 * 10 ^ d
  have hK_pos : 1 ≤ K := by
    have : 1 ≤ 10 ^ d := Nat.one_le_pow d 10 (by decide)
    dsimp [K]; omega
  obtain ⟨n, hn, hlt⟩ := hdens K (d + q + 2) hK_pos
  let t := n - d
  have ht_ge : q + 2 ≤ t := by dsimp [t]; omega
  have ht1 : 1 ≤ t := by omega
  have hdn : d + t = n := by dsimp [t]; omega
  have hlow := h1 m q r t hm hmiss hq hr ht1
  rw [show (Nat.digits 10 m).length = d from rfl, hdn] at hlow
  have hshell_eq : 10 ^ n = 10 ^ (n - 1) + 9 * 10 ^ (n - 1) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  have hup : ((Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter fun x => x % q = r).card ≤
      9 * 10 ^ (n - 1) / q + 1 := by
    rw [hshell_eq]
    exact ap_card_Ico_le (10 ^ (n - 1)) (9 * 10 ^ (n - 1)) q r hq
  have hstrict : K * (9 * 10 ^ (t - 1) / q) < 9 * 10 ^ (n - 1) / q + 1 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left K hlow) (lt_of_lt_of_le hlt hup)
  have hle_div : K * (9 * 10 ^ (t - 1) / q) ≤ 9 * 10 ^ (n - 1) / q := by omega
  have hmul_q : q * (K * (9 * 10 ^ (t - 1) / q)) ≤ 9 * 10 ^ (n - 1) :=
    le_trans (Nat.mul_le_mul_left q hle_div) (Nat.mul_div_le _ _)
  have hrem : 9 * 10 ^ (t - 1) ≤ q * (9 * 10 ^ (t - 1) / q) + q := by
    have hdm := Nat.div_add_mod (9 * 10 ^ (t - 1)) q
    have hml := Nat.mod_lt (9 * 10 ^ (t - 1)) (by omega : 0 < q)
    omega
  have hmul_K : K * (9 * 10 ^ (t - 1)) ≤ K * (q * (9 * 10 ^ (t - 1) / q) + q) :=
    Nat.mul_le_mul_left K hrem
  have hK_assoc : K * (q * (9 * 10 ^ (t - 1) / q) + q) =
      q * (K * (9 * 10 ^ (t - 1) / q)) + K * q := by ring
  have hmain : K * (9 * 10 ^ (t - 1)) ≤ 9 * 10 ^ (n - 1) + K * q := by
    rw [hK_assoc] at hmul_K; omega
  have hpow_lhs : K * (9 * 10 ^ (t - 1)) = 180 * 10 ^ (n - 1) := by
    dsimp [K]
    calc 20 * 10 ^ d * (9 * 10 ^ (t - 1)) = 180 * (10 ^ d * 10 ^ (t - 1)) := by ring
      _ = 180 * 10 ^ (d + (t - 1)) := by rw [← pow_add]
      _ = 180 * 10 ^ (n - 1) := by congr 2; omega
  have hq_lt : q < 10 ^ q := lt_ten_pow q
  have hpow_q : 10 ^ d * q ≤ 10 ^ (n - 2) := by
    calc 10 ^ d * q ≤ 10 ^ d * 10 ^ q := Nat.mul_le_mul_left _ hq_lt.le
      _ = 10 ^ (d + q) := (pow_add 10 d q).symm
      _ ≤ 10 ^ (n - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have h10n : 10 ^ (n - 1) = 10 * 10 ^ (n - 2) := by
    have : n - 1 = (n - 2) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  have hKq_le : K * q ≤ 2 * 10 ^ (n - 1) := by
    dsimp [K]
    rw [h10n]
    calc 20 * 10 ^ d * q = 20 * (10 ^ d * q) := by ring
      _ ≤ 20 * 10 ^ (n - 2) := Nat.mul_le_mul_left 20 hpow_q
      _ = 2 * (10 * 10 ^ (n - 2)) := by ring
  have hpos_shell : 0 < 10 ^ (n - 1) := by positivity
  omega

end OMA.R_oeis_a303462_R1_H2_R6
