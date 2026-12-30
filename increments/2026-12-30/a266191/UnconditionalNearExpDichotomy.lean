import UnconditionalOddCountTradeoff

/-!
# A266191. Unconditional Near-Exponential Blowup Dichotomy for `1 mod 4` Odd-Term Infiniteness

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Built on top of `UnconditionalOddCountTradeoff` and merged `OMA.R_oeis_a266191_R2` (PR #344571).
License: Apache 2.0.

Merged `R2.lean` (#344571) proved unconditionally that infinitely many odd integers congruent
to `3 (mod 4)` appear in OEIS A266191, while infiniteness of actual odd terms congruent to
`1 (mod 4)` (`∀ B, ∃ N, B ≤ U1 N`) remains open.

Here we prove the **Unconditional Near-Exponential Blowup Dichotomy** (zero hypotheses,
zero `sorry`, pure `ℕ` arithmetic, standard Lean axioms only):

1. `unconditional_class1_infinite_or_near_exp_blowup`:
   **EITHER** infinitely many distinct actual odd integers congruent to `1 (mod 4)` appear in
   OEIS A266191 (`∀ B : ℕ, ∃ N : ℕ, B ≤ U1 N`),
   **OR** there exist explicit constants `K ≥ 1` and `N₀` such that for **EVERY** `N ≥ N₀`,
   there exists `1 ≤ n ≤ N` with `(a n).divMaxPow 2 % 4 = 3` and
   `2 ^ (N / (K * (Nat.log 2 N + 1))) < (a n).divMaxPow 2`.

   In particular, the **only** way `1 mod 4` odd terms can fail to be infinite is if the
   maximum class-3 odd part `B3 N` blows up at near-exponential speed `2^(Ω(N / log N))`
   at **every** sufficiently large scale `N`.

2. `unconditional_subexp_implies_class1_infinite`:
   Contrapositively, if on arbitrarily large scales `N` the maximum class-3 odd part stays
   sub-exponential (`≤ 2^(N / (K * (Nat.log 2 N + 1)))` for every fixed `K ≥ 1`), then
   infinitely many distinct actual odd integers `≡ 1 (mod 4)` MUST appear in OEIS A266191.

3. `unconditional_sqrt_exp_implies_class1_infinite`:
   In particular, if `∀ B, ∃ N ≥ B` where every class-3 odd part up to `N` is at most
   `2 ^ Nat.sqrt N`, then infinitely many distinct odd integers `≡ 1 (mod 4)` appear in A266191.
-/

namespace OMA.Odd266.UnconditionalNearExpDichotomy

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R2
open OMA.Odd266.UnconditionalOddCountTradeoff
open Classical

section Helpers

private lemma two_mul_le_two_pow {k : ℕ} (hk : 1 ≤ k) : 2 * k ≤ 2 ^ k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction r with
  | zero => decide
  | succ r ih =>
    have h1 : r + 1 + 1 = (r + 1) + 1 := by omega
    rw [h1, pow_succ]
    omega

private lemma mul_two_pow_le_two_pow {k m : ℕ} (hk : 1 ≤ k) (hm : 2 * k ≤ m) :
    m * 2 ^ k ≤ 2 ^ m := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction t with
  | zero =>
    rw [zero_add]
    conv_rhs => rw [show 2 * k = k + k by omega, pow_add]
    exact Nat.mul_le_mul_right (2 ^ k) (two_mul_le_two_pow hk)
  | succ t ih =>
    have h1 : t + 1 + 2 * k = (t + 2 * k) + 1 := by omega
    rw [h1, pow_succ]
    have hge1 : 1 ≤ t + 2 * k := by omega
    have hstep : (t + 2 * k + 1) * 2 ^ k ≤ 2 * ((t + 2 * k) * 2 ^ k) := by
      have : t + 2 * k + 1 ≤ 2 * (t + 2 * k) := by omega
      calc (t + 2 * k + 1) * 2 ^ k
          ≤ (2 * (t + 2 * k)) * 2 ^ k := Nat.mul_le_mul_right _ this
        _ = 2 * ((t + 2 * k) * 2 ^ k) := by ring
    linarith

private lemma linear_beats_log (A : ℕ) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → A * (Nat.log 2 N + 1) + 2000 < 20 * N := by
  let k := A + 2001
  have hk : 1 ≤ k := by dsimp only [k]; omega
  refine ⟨2 ^ (2 * k), ?_, ?_⟩
  · have h4 : 2 ^ 2 ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · intro N hN
    let m := Nat.log 2 N
    have hm_ge : 2 * k ≤ m := by
      dsimp only [m]
      have hlog := Nat.log_mono_right (b := 2) hN
      rwa [Nat.log_pow (by decide : 1 < 2)] at hlog
    have hN_ne : N ≠ 0 := by
      have : 0 < 2 ^ (2 * k) := by positivity
      omega
    have hpow_le : 2 ^ m ≤ N := Nat.pow_log_le_self 2 hN_ne
    have hmul : m * 2 ^ k ≤ N := (mul_two_pow_le_two_pow hk hm_ge).trans hpow_le
    have hk_le : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
    have hmk : m * k ≤ N := (Nat.mul_le_mul_left m hk_le).trans hmul
    have hm2 : 2 ≤ m := by omega
    have hA_le : A * (m + 1) ≤ 2 * (m * A) := by
      have : m + 1 ≤ 2 * m := by omega
      calc A * (m + 1) ≤ A * (2 * m) := Nat.mul_le_mul_left A this
        _ = 2 * (m * A) := by ring
    have hmk_split : m * k = m * A + m * 2001 := by dsimp only [k]; ring
    have hm2001 : 2000 ≤ m * 2001 := by nlinarith
    have h2N : A * (m + 1) + 2000 ≤ 2 * N := by linarith
    have hNpos : 1 ≤ N := by omega
    change A * (m + 1) + 2000 < 20 * N
    omega

private lemma tb_pow_two_sq_le {N s : ℕ} (hsN : s + 2 ≤ N) :
    tb ((2 ^ s) ^ 2) ≤ 490 * (s * (Nat.log 2 N + 1)) + 980 * (Nat.log 2 N + 1) := by
  have hsq : (2 ^ s) ^ 2 = 4 ^ s := by
    rw [← pow_mul, mul_comm s 2, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
  rw [hsq]
  dsimp only [tb]
  rw [Nat.log_pow (by decide : 1 < 4)]
  have hlog2 : Nat.log 2 (s + 2) ≤ Nat.log 2 N := Nat.log_mono_right hsN
  have hfac : 70 * (Nat.log 2 (s + 2) + 1) + 420 ≤ 490 * (Nat.log 2 N + 1) := by omega
  calc (s + 2) * (70 * (Nat.log 2 (s + 2) + 1) + 420)
      ≤ (s + 2) * (490 * (Nat.log 2 N + 1)) := Nat.mul_le_mul_left _ hfac
    _ = 490 * (s * (Nat.log 2 N + 1)) + 980 * (Nat.log 2 N + 1) := by ring

end Helpers

/-- **Unconditional Near-Exponential Blowup Dichotomy**:
EITHER infinitely many distinct actual odd integers congruent to `1 (mod 4)` appear in
OEIS A266191 (`∀ B, ∃ N, B ≤ U1 N`),
OR there exist `K ≥ 1` and `N₀` such that for EVERY `N ≥ N₀`, some class-3 term up to `N`
exceeds `2 ^ (N / (K * (Nat.log 2 N + 1)))`. -/
theorem unconditional_class1_infinite_or_near_exp_blowup :
    (∀ B : ℕ, ∃ N : ℕ, B ≤ U1 N) ∨
    (∃ K N₀ : ℕ, 1 ≤ K ∧ ∀ N : ℕ, N₀ ≤ N →
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧ (a n).divMaxPow 2 % 4 = 3 ∧
        2 ^ (N / (K * (Nat.log 2 N + 1))) < (a n).divMaxPow 2) := by
  by_cases hinf : ∀ B : ℕ, ∃ N : ℕ, B ≤ U1 N
  · exact Or.inl hinf
  · right
    push Not at hinf
    obtain ⟨C, hC⟩ := hinf
    let K := 3000 * (C + 1)
    let A := 6000000 * (C + 1)
    obtain ⟨N₀, hN₀4, hbeat⟩ := linear_beats_log A
    refine ⟨K, N₀, by dsimp only [K]; omega, ?_⟩
    intro N hN
    have hN4 : 4 ≤ N := le_trans hN₀4 hN
    let s := N / (K * (Nat.log 2 N + 1))
    let M := 2 ^ s
    have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (by decide)
    have hK_ge : 3000 ≤ K := by dsimp only [K]; omega
    have hs_le : s ≤ N / 3000 := by
      dsimp only [s]
      exact Nat.div_le_div_left (by nlinarith) (by decide)
    have hsN : s + 2 ≤ N := by omega
    by_contra hno
    push Not at hno
    have htrade := unconditional_class1_odd_count_tradeoff hN4 hM1 hno
    have hU1 : U1 N ≤ C := le_of_lt (hC N)
    have hbound : N / 3 ≤ C * (2 * Nat.log 2 N + 2 * tb (M ^ 2) + 7) :=
      htrade.trans (Nat.mul_le_mul_right _ hU1)
    have htb : tb (M ^ 2) ≤ 490 * (s * (Nat.log 2 N + 1)) + 980 * (Nat.log 2 N + 1) :=
      tb_pow_two_sq_le hsN
    have hs_mul : s * (K * (Nat.log 2 N + 1)) ≤ N := Nat.div_mul_le_self N _
    have hCs : 3000 * C * (s * (Nat.log 2 N + 1)) ≤ N := by
      have h1 : 3000 * C ≤ K := by dsimp only [K]; omega
      calc 3000 * C * (s * (Nat.log 2 N + 1))
          ≤ K * (s * (Nat.log 2 N + 1)) := Nat.mul_le_mul_right _ h1
        _ = s * (K * (Nat.log 2 N + 1)) := by ring
        _ ≤ N := hs_mul
    have h3000 : 1000 * N ≤ 3000 * (N / 3) + 2000 := by omega
    have hmul3000 : 3000 * (N / 3) ≤ 3000 * C * (2 * Nat.log 2 N + 2 * tb (M ^ 2) + 7) := by
      calc 3000 * (N / 3)
          ≤ 3000 * (C * (2 * Nat.log 2 N + 2 * tb (M ^ 2) + 7)) := Nat.mul_le_mul_left 3000 hbound
        _ = 3000 * C * (2 * Nat.log 2 N + 2 * tb (M ^ 2) + 7) := by ring
    have hstep1 : 3000 * C * (2 * tb (M ^ 2)) ≤
        980 * N + 5880000 * C * (Nat.log 2 N + 1) := by
      have h1 := Nat.mul_le_mul_left (3000 * C * 2) htb
      have h2 : 3000 * C * 2 * (490 * (s * (Nat.log 2 N + 1)) + 980 * (Nat.log 2 N + 1)) =
          980 * (3000 * C * (s * (Nat.log 2 N + 1))) + 5880000 * C * (Nat.log 2 N + 1) := by ring
      have h3 : 3000 * C * (2 * tb (M ^ 2)) = 3000 * C * 2 * tb (M ^ 2) := by ring
      have h4 : 980 * (3000 * C * (s * (Nat.log 2 N + 1))) ≤ 980 * N :=
        Nat.mul_le_mul_left 980 hCs
      linarith
    have hstep2 : 3000 * C * (2 * Nat.log 2 N + 7) ≤ 21000 * C * (Nat.log 2 N + 1) := by
      have h1 : 2 * Nat.log 2 N + 7 ≤ 7 * (Nat.log 2 N + 1) := by omega
      calc 3000 * C * (2 * Nat.log 2 N + 7)
          ≤ 3000 * C * (7 * (Nat.log 2 N + 1)) := Nat.mul_le_mul_left _ h1
        _ = 21000 * C * (Nat.log 2 N + 1) := by ring
    have hA_ge : 5880000 * C + 21000 * C ≤ A := by dsimp only [A]; omega
    have hstepA : (5880000 * C + 21000 * C) * (Nat.log 2 N + 1) ≤ A * (Nat.log 2 N + 1) :=
      Nat.mul_le_mul_right _ hA_ge
    have hlt := hbeat N hN
    linarith

/-- Contrapositively: if on arbitrarily large scales `N`, class-3 odd parts stay below
`2 ^ (N / (K * (Nat.log 2 N + 1)))` for every `K ≥ 1`, then infinitely many distinct odd
integers congruent to `1 (mod 4)` appear in OEIS A266191. -/
theorem unconditional_subexp_implies_class1_infinite
    (hsub : ∀ K N₀ : ℕ, 1 ≤ K → ∃ N : ℕ, N₀ ≤ N ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ N → (a n).divMaxPow 2 % 4 = 3 →
        (a n).divMaxPow 2 ≤ 2 ^ (N / (K * (Nat.log 2 N + 1)))) :
    ∀ B : ℕ, ∃ N : ℕ, B ≤ U1 N := by
  rcases unconditional_class1_infinite_or_near_exp_blowup with hinf | ⟨K, N₀, hK1, hblow⟩
  · exact hinf
  · exfalso
    obtain ⟨N, hN, hle⟩ := hsub K N₀ hK1
    obtain ⟨n, hn1, hnN, hmod3, hgt⟩ := hblow N hN
    exact hgt.not_ge (hle n hn1 hnN hmod3)

/-- In particular, if on arbitrarily large scales `N` every class-3 odd part up to `N` is
bounded by `2 ^ Nat.sqrt N`, then infinitely many distinct odd integers `≡ 1 (mod 4)` appear
in OEIS A266191. -/
theorem unconditional_sqrt_exp_implies_class1_infinite
    (hsqrt : ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ N → (a n).divMaxPow 2 % 4 = 3 →
        (a n).divMaxPow 2 ≤ 2 ^ Nat.sqrt N) :
    ∀ B : ℕ, ∃ N : ℕ, B ≤ U1 N := by
  apply unconditional_subexp_implies_class1_infinite
  intro K N₀ hK1
  let k := 3 * K + 4
  have hk1 : 1 ≤ k := by dsimp only [k]; omega
  let N₂ := max N₀ (2 ^ (4 * k + 2))
  obtain ⟨N, hN, hle⟩ := hsqrt N₂
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hNpow : 2 ^ (4 * k + 2) ≤ N := le_trans (le_max_right _ _) hN
  refine ⟨N, hN0, fun n hn1 hnN hmod3 => ?_⟩
  have hbase := hle n hn1 hnN hmod3
  have hsqrt_le : Nat.sqrt N ≤ N / (K * (Nat.log 2 N + 1)) := by
    have hKpos : 0 < K * (Nat.log 2 N + 1) := Nat.mul_pos hK1 (Nat.succ_pos _)
    rw [Nat.le_div_iff_mul_le hKpos]
    have hsq : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
    let m := Nat.log 2 N
    have hm_ge : 4 * k + 2 ≤ m := by
      dsimp only [m]
      have hlog := Nat.log_mono_right (b := 2) hNpow
      rwa [Nat.log_pow (by decide : 1 < 2)] at hlog
    have hN_ne : N ≠ 0 := by
      have : 0 < 2 ^ (4 * k + 2) := by positivity
      omega
    have hpow_le : 2 ^ m ≤ N := Nat.pow_log_le_self 2 hN_ne
    have hhalf_ge : 2 * k ≤ m / 2 := by omega
    have hstep := mul_two_pow_le_two_pow hk1 hhalf_ge
    have h3K : 3 * K ≤ 2 ^ k := (show 3 * K ≤ k by dsimp only [k]; omega).trans
      (Nat.le_of_lt Nat.lt_two_pow_self)
    have hm3 : m + 1 ≤ 3 * (m / 2) := by omega
    have hKlog_le_pow : K * (m + 1) ≤ 2 ^ (m / 2) := by
      calc K * (m + 1) ≤ K * (3 * (m / 2)) := Nat.mul_le_mul_left K hm3
        _ = (m / 2) * (3 * K) := by ring
        _ ≤ (m / 2) * 2 ^ k := Nat.mul_le_mul_left _ h3K
        _ ≤ 2 ^ (m / 2) := hstep
    have hsq_le : (K * (m + 1)) * (K * (m + 1)) ≤ N := by
      calc (K * (m + 1)) * (K * (m + 1))
          ≤ 2 ^ (m / 2) * 2 ^ (m / 2) := Nat.mul_le_mul hKlog_le_pow hKlog_le_pow
        _ = 2 ^ (m / 2 + m / 2) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ N := hpow_le
    have hKlog_le_sqrt : K * (m + 1) ≤ Nat.sqrt N := Nat.le_sqrt.mpr hsq_le
    exact (Nat.mul_le_mul_left (Nat.sqrt N) hKlog_le_sqrt).trans hsq
  exact hbase.trans (Nat.pow_le_pow_right (by decide) hsqrt_le)

end OMA.Odd266.UnconditionalNearExpDichotomy
