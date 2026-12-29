import SlowGrowth
import Dichotomy
import WordsResidues

/-!
# Residue-class density obstructions to full power-scale growth
Liuning Peng (@Magicalliuning), with Antigravity (2026-12-29).
Builds on ZeroCost.lean (prefix_step), SlowGrowth.lean (cover_terms),
Dichotomy.lean (quotient_prefix), and WordsResidues.lean (AllEndings,
Disjunctive, words_iff_endings).

Main results for any guarded sequence `a` with `FullGrowth (Set.range a)`:
1. `full_growth_limsup_residue`: every residue class c mod 10^k exceeds any
   rational density u/v < 1/10^k at arbitrarily large decimal cutoffs.
2. `full_growth_liminf_residue`: every residue class c mod 10^k falls below any
   rational density u/v > 1/10^k at arbitrarily large decimal cutoffs.
3. `full_growth_to_all_mod`: every residue class modulo ANY positive integer q
   recurs arbitrarily late.
4. `greedy_full_growth_to_disjunctive`: for the greedy A301743 stream,
   `FullGrowth (Set.range a) → AllEndings a → Disjunctive a`.
-/

namespace Sum301.ZeroCost
open OMA.S_oeis_a301743
open scoped Classical

theorem prefix_steps {a : ℕ → ℕ} {r : ℕ} (cut : Guarded a r) (n k : ℕ) :
    (levels (Prefixes a r) (n + k)).card ≤
      (levels (Prefixes a r) n).card +
      9 * (∑ j ∈ Finset.range k, (levels (Set.range a) (n + j)).card) + 9 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Finset.sum_range_succ, Nat.mul_add, Nat.mul_succ]
    have h := prefix_step cut (n + k)
    omega

theorem geom_sum_nine (k : ℕ) : 9 * (∑ j ∈ Finset.range k, 10^j) = 10^k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih, pow_succ]
    have hpos : 1 ≤ 10^k := Nat.one_le_pow _ _ (by decide)
    omega

theorem binom_lower (x m : ℕ) (hx : 0 < x) : x^m ≤ (x - 1)^m + m * x^(m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp; omega
    | succ m =>
      have ih' : x^(m + 1) ≤ (x - 1)^(m + 1) + (m + 1) * x^m := by
        simpa using ih
      have h1 : x^(m + 1) * (x - 1) ≤ ((x - 1)^(m + 1) + (m + 1) * x^m) * (x - 1) :=
        Nat.mul_le_mul_right (x - 1) ih'
      rw [Nat.add_mul] at h1
      have h3 : (m + 1) * x^m * (x - 1) ≤ (m + 1) * x^m * x :=
        Nat.mul_le_mul_left _ (Nat.sub_le x 1)
      have h4 : x^(m + 1) * (x - 1) + x^(m + 1) = x^(m + 2) := by
        calc
          x^(m + 1) * (x - 1) + x^(m + 1) = x^(m + 1) * ((x - 1) + 1) := by ring
          _ = x^(m + 1) * x := by rw [Nat.sub_add_cancel hx]
          _ = x^(m + 2) := (pow_succ x (m + 1)).symm
      have h5 : (x - 1)^(m + 1) * (x - 1) = (x - 1)^(m + 2) := (pow_succ (x - 1) (m + 1)).symm
      have h6 : (m + 1) * x^m * x + x^(m + 1) = (m + 2) * x^(m + 1) := by
        rw [Nat.mul_assoc, ← pow_succ x m]; ring
      change x^(m + 2) ≤ (x - 1)^(m + 2) + (m + 2) * x^(m + 1)
      omega

theorem binom_upper (p m : ℕ) : p^m + m * p^(m - 1) ≤ (p + 1)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      have ih' : p^(m + 1) + (m + 1) * p^m ≤ (p + 1)^(m + 1) := by simpa using ih
      have h1 : (p + 1) * (p^(m + 1) + (m + 1) * p^m) ≤ (p + 1) * (p + 1)^(m + 1) :=
        Nat.mul_le_mul_left _ ih'
      have hlhs : (p + 1) * (p^(m + 1) + (m + 1) * p^m) =
          p^(m + 2) + (m + 2) * p^(m + 1) + (m + 1) * p^m := by
        rw [pow_succ' p (m + 1), pow_succ' p m]; ring
      have hrhs : (p + 1) * (p + 1)^(m + 1) = (p + 1)^(m + 2) := (pow_succ' (p + 1) (m + 1)).symm
      change p^(m + 2) + (m + 2) * p^(m + 1) ≤ (p + 1)^(m + 2)
      omega

/-- Unified exponential upper bound for a monotone sequence satisfying a
shifted 2k-step linear recurrence whose characteristic value at 10 lies
strictly below 10. -/
theorem weighted_exp_bound {q : ℕ → ℕ} (mono : Monotone q)
    {k w0 A M N : ℕ} (hk : 0 < k) (hw0 : 0 < w0) (hM : 0 < M)
    (hrec : ∀ m ≥ N, w0 * q (m + 2 * k) ≤
      w0 * q (m + k) + 9 * A * (∑ j ∈ Finset.range k, q (m + j)))
    (hmargin : M^(2 * k) * (w0 * 10^k + A * (10^k - 1)) ≤ w0 * (10 * M - 1)^(2 * k)) :
    let P := 10 * M - 1
    let K := M^(N + 2 * k) * q (N + 2 * k)
    ∀ n : ℕ, M^n * q n ≤ K * P^n := by
  intro P K n
  have hP : 0 < P := by unfold P; omega
  have hP10 : P ≤ 10 * M := Nat.sub_le _ _
  have hW : 10 ≤ 10^k := by simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hk
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n < N + 2 * k
    · calc
        M^n * q n ≤ M^(N + 2 * k) * q (N + 2 * k) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right hM hlt.le) (mono hlt.le)
        _ = K * 1 := by simp [K]
        _ ≤ K * P^n := Nat.mul_le_mul_left K (Nat.one_le_pow _ _ hP)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 2 * k ≤ n by omega)
      have hmN : N ≤ m := by omega
      rw [Nat.add_comm]
      have hmul : M^(m + 2 * k) * (w0 * q (m + 2 * k)) ≤
          M^(m + 2 * k) * (w0 * q (m + k)) +
          M^(m + 2 * k) * (9 * A * ∑ j ∈ Finset.range k, q (m + j)) := by
        simpa [Nat.mul_add] using Nat.mul_le_mul_left (M^(m + 2 * k)) (hrec m hmN)
      have ht0 : M^(m + 2 * k) * (w0 * q (m + 2 * k)) = w0 * (M^(m + 2 * k) * q (m + 2 * k)) := by
        ring
      have ht1 : M^(m + 2 * k) * (w0 * q (m + k)) = w0 * (M^k * (M^(m + k) * q (m + k))) := by
        rw [show m + 2 * k = k + (m + k) by omega, pow_add]; ring
      have ht2 : M^(m + 2 * k) * (9 * A * ∑ j ∈ Finset.range k, q (m + j)) =
          9 * A * ∑ j ∈ Finset.range k, M^(2 * k - j) * (M^(m + j) * q (m + j)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        have hjk : j < k := Finset.mem_range.mp hj
        rw [show m + 2 * k = (2 * k - j) + (m + j) by omega, pow_add]; ring
      have hb1 : w0 * (M^k * (M^(m + k) * q (m + k))) ≤ K * P^m * (w0 * (M^k * P^k)) := by
        calc
          w0 * (M^k * (M^(m + k) * q (m + k)))
              ≤ w0 * (M^k * (K * P^(m + k))) :=
                Nat.mul_le_mul_left w0 (Nat.mul_le_mul_left _ (ih (m + k) (by omega)))
          _ = K * P^m * (w0 * (M^k * P^k)) := by rw [pow_add]; ring
      have hb2 : 9 * A * ∑ j ∈ Finset.range k, M^(2 * k - j) * (M^(m + j) * q (m + j)) ≤
          K * P^m * (9 * A * ∑ j ∈ Finset.range k, M^(2 * k - j) * P^j) := by
        have hs : ∑ j ∈ Finset.range k, M^(2 * k - j) * (M^(m + j) * q (m + j)) ≤
            ∑ j ∈ Finset.range k, K * P^m * (M^(2 * k - j) * P^j) := by
          apply Finset.sum_le_sum
          intro j hj
          have hjk : j < k := Finset.mem_range.mp hj
          calc
            M^(2 * k - j) * (M^(m + j) * q (m + j))
                ≤ M^(2 * k - j) * (K * P^(m + j)) :=
                  Nat.mul_le_mul_left _ (ih (m + j) (by omega))
            _ = K * P^m * (M^(2 * k - j) * P^j) := by rw [pow_add]; ring
        calc
          9 * A * ∑ j ∈ Finset.range k, M^(2 * k - j) * (M^(m + j) * q (m + j))
              ≤ 9 * A * ∑ j ∈ Finset.range k, K * P^m * (M^(2 * k - j) * P^j) :=
                Nat.mul_le_mul_left _ hs
          _ = K * P^m * (9 * A * ∑ j ∈ Finset.range k, M^(2 * k - j) * P^j) := by
                rw [← Finset.mul_sum]; ring
      have hfac1 : w0 * (M^k * P^k) ≤ M^(2 * k) * (w0 * 10^k) := by
        calc
          w0 * (M^k * P^k) ≤ w0 * (M^k * (10 * M)^k) :=
            Nat.mul_le_mul_left w0 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP10 k))
          _ = M^(2 * k) * (w0 * 10^k) := by
                rw [mul_pow, show 2 * k = k + k by omega, pow_add]; ring
      have hfac2 : 9 * A * ∑ j ∈ Finset.range k, M^(2 * k - j) * P^j ≤
          M^(2 * k) * (A * (10^k - 1)) := by
        have hs : ∑ j ∈ Finset.range k, M^(2 * k - j) * P^j ≤
            ∑ j ∈ Finset.range k, M^(2 * k) * 10^j := by
          apply Finset.sum_le_sum
          intro j hj
          have hjk : j < k := Finset.mem_range.mp hj
          have hstep_j : M^(2 * k - j) * (10 * M)^j = M^(2 * k) * 10^j := by
            rw [mul_pow]
            calc
              M^(2 * k - j) * (10^j * M^j) = (M^(2 * k - j) * M^j) * 10^j := by ring
              _ = M^(2 * k) * 10^j := by rw [← pow_add, show (2 * k - j) + j = 2 * k by omega]
          exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP10 j)).trans_eq hstep_j
        calc
          9 * A * ∑ j ∈ Finset.range k, M^(2 * k - j) * P^j
              ≤ 9 * A * ∑ j ∈ Finset.range k, M^(2 * k) * 10^j :=
                Nat.mul_le_mul_left _ hs
          _ = M^(2 * k) * (A * (9 * ∑ j ∈ Finset.range k, 10^j)) := by
                rw [← Finset.mul_sum]; ring
          _ = M^(2 * k) * (A * (10^k - 1)) := by rw [geom_sum_nine k]
      rw [ht0, ht1, ht2] at hmul
      apply Nat.le_of_mul_le_mul_left _ hw0
      calc
        w0 * (M^(m + 2 * k) * q (m + 2 * k))
            ≤ K * P^m * (w0 * (M^k * P^k)) +
              K * P^m * (9 * A * ∑ j ∈ Finset.range k, M^(2 * k - j) * P^j) :=
              hmul.trans (Nat.add_le_add hb1 hb2)
        _ = K * P^m * (w0 * (M^k * P^k) + 9 * A * ∑ j ∈ Finset.range k, M^(2 * k - j) * P^j) := by
              rw [← Nat.mul_add]
        _ ≤ K * P^m * (M^(2 * k) * (w0 * 10^k) + M^(2 * k) * (A * (10^k - 1))) :=
              Nat.mul_le_mul_left _ (Nat.add_le_add hfac1 hfac2)
        _ = K * P^m * (M^(2 * k) * (w0 * 10^k + A * (10^k - 1))) := by rw [← Nat.mul_add]
        _ ≤ K * P^m * (w0 * P^(2 * k)) := Nat.mul_le_mul_left _ hmargin
        _ = w0 * (K * P^(m + 2 * k)) := by rw [pow_add]; ring

/-- Any exponential bound with ratio (10*M - 1)/M < 10 refutes FullGrowth. -/
theorem exp_bound_not_full_growth {a : ℕ → ℕ} {M K : ℕ} (hM : 0 < M) (hK : 0 < K)
    (hbound : ∀ n : ℕ, M^n * (levels (Set.range a) n).card ≤ K * (10 * M - 1)^n) :
    ¬ FullGrowth (Set.range a) := by
  let P := 10 * M - 1
  have hP : 0 < P := by unfold P; omega
  have hP1 : P + 1 = 10 * M := by unfold P; omega
  let T := 20 * K * M
  have hT : 0 < T := by unfold T; positivity
  have hstep : K * P^T ≤ (10^T - 1) * M^T := by
    have hbu := binom_upper P T
    have h1 : P * (P^T + T * P^(T - 1)) ≤ P * (P + 1)^T := Nat.mul_le_mul_left P hbu
    have hlhs : P * (P^T + T * P^(T - 1)) = (P + T) * P^T := by
      have : P * P^(T - 1) = P^T := by rw [← pow_succ', show T - 1 + 1 = T by omega]
      calc
        P * (P^T + T * P^(T - 1)) = P * P^T + T * (P * P^(T - 1)) := by ring
        _ = (P + T) * P^T := by rw [this]; ring
    have h2K : 2 * K * P ≤ P + T := by
      have : P ≤ 10 * M := Nat.sub_le _ _
      have : 2 * K * P ≤ 2 * K * (10 * M) := Nat.mul_le_mul_left _ this
      have : 2 * K * (10 * M) = T := by unfold T; ring
      omega
    have h2 : 2 * K * P * P^T ≤ P * (10 * M)^T := by
      rw [← hP1]
      exact (Nat.mul_le_mul_right (P^T) h2K).trans (hlhs.symm.trans_le h1)
    have h3 : 2 * K * P^T ≤ (10 * M)^T :=
      Nat.le_of_mul_le_mul_left
        (by simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h2) hP
    have h10T : 10^T ≤ 2 * (10^T - 1) := by
      have : 10 ≤ 10^T := by simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hT
      omega
    rw [mul_pow] at h3
    have h4 : 2 * (K * P^T) ≤ 2 * ((10^T - 1) * M^T) := by
      calc
        2 * (K * P^T) = 2 * K * P^T := by ring
        _ ≤ 10^T * M^T := h3
        _ ≤ (2 * (10^T - 1)) * M^T := Nat.mul_le_mul_right _ h10T
        _ = 2 * ((10^T - 1) * M^T) := by ring
    exact Nat.le_of_mul_le_mul_left h4 (by decide : 0 < 2)
  let b := 10^T
  have hb : 1 < b := Nat.one_lt_pow hT.ne' (by decide)
  intro hfull
  obtain ⟨t, ht⟩ := hfull b hb
  have hpow_eq : b^t = 10^(T * t) := (pow_mul 10 T t).symm
  have hbelow : (b - 1)^t < (levels (Set.range a) (T * t)).card :=
    ht (levels (Set.range a) (T * t))
      (fun x hx hf => at_level.mpr ⟨hpow_eq ▸ hx, hf⟩)
  have hcap : (levels (Set.range a) (T * t)).card ≤ (b - 1)^t := by
    cases t with
    | zero =>
      rw [Nat.mul_zero, pow_zero]
      exact (Finset.card_le_card (show levels (Set.range a) 0 ⊆ Finset.range 1 from
        fun x hx => Finset.mem_range.mpr (by simpa using (at_level.mp hx).1))).trans (by simp)
    | succ t =>
      apply Nat.le_of_mul_le_mul_left _ (show 0 < M^(T * (t + 1)) by positivity)
      calc
        M^(T * (t + 1)) * (levels (Set.range a) (T * (t + 1))).card
            ≤ K * P^(T * (t + 1)) := hbound (T * (t + 1))
        _ = (K * P^T) * (P^T)^t := by rw [pow_mul, pow_succ']; ring
        _ ≤ ((b - 1) * M^T) * ((b - 1) * M^T)^t := by
              apply Nat.mul_le_mul hstep
              apply Nat.pow_le_pow_left
              exact (Nat.le_mul_of_pos_left _ hK).trans hstep
        _ = M^(T * (t + 1)) * (b - 1)^(t + 1) := by
              have hpowb : ((b - 1) * M^T) * ((b - 1) * M^T)^t = ((b - 1) * M^T)^(t + 1) :=
                (pow_succ' _ _).symm
              rw [hpowb, mul_pow, ← pow_mul, Nat.mul_comm]
  exact hbelow.not_ge hcap

/-- Common margin lemma: if `w0 * 10^k + A * (10^k - 1) + (10^k - 1) * d = w0 * (10^k)^2`
with `1 ≤ d` and `w0 ≤ v`, then `M := k * v * 10^k` gives a strict margin below 10. -/
theorem margin_of_gap {k w0 v A d : ℕ} (hk : 0 < k) (hwv : w0 ≤ v) (hd : 1 ≤ d)
    (hgap : (w0 * 10^k + A * (10^k - 1)) + (10^k - 1) * d = w0 * (10^k)^2) :
    (k * v * 10^k)^(2 * k) * (w0 * 10^k + A * (10^k - 1)) ≤
      w0 * (10 * (k * v * 10^k) - 1)^(2 * k) := by
  let W := 10^k
  let M := k * v * W
  let P := 10 * M - 1
  have hW : 10 ≤ W := by simpa [W] using Nat.pow_le_pow_right (by decide : 0 < 10) hk
  have hv_pos : 0 < v := by
    by_contra! hz
    have hv0 : v = 0 := by omega
    have hw0 : w0 = 0 := by omega
    have hgap' : (w0 * W + A * (W - 1)) + (W - 1) * d = w0 * W^2 := hgap
    rw [hw0] at hgap'
    have hpos : 0 < (W - 1) * d := Nat.mul_pos (by omega) (by omega)
    omega
  have hM : 0 < M := by unfold M; positivity
  have hpow : (10 * M)^(2 * k) = W^2 * M^(2 * k) := by
    rw [mul_pow, show 10^(2 * k) = W^2 by unfold W; rw [Nat.mul_comm, pow_mul]]
  have hbl' : (10 * M)^(2 * k) ≤ P^(2 * k) + 2 * k * (10 * M)^(2 * k - 1) := by
    simpa [P] using binom_lower (10 * M) (2 * k) (by positivity)
  have hmul : 10 * M * w0 * (10 * M)^(2 * k) ≤
      10 * M * w0 * P^(2 * k) + 2 * k * w0 * (10 * M)^(2 * k) := by
    have h1 := Nat.mul_le_mul_left (10 * M * w0) hbl'
    have heq_rhs : 10 * M * w0 * (2 * k * (10 * M)^(2 * k - 1)) =
        2 * k * w0 * (10 * M)^(2 * k) := by
      calc
        10 * M * w0 * (2 * k * (10 * M)^(2 * k - 1))
            = 2 * k * w0 * (10 * M * (10 * M)^(2 * k - 1)) := by ring
        _ = 2 * k * w0 * (10 * M)^(2 * k) := by
              rw [← pow_succ', show 2 * k - 1 + 1 = 2 * k by omega]
    rwa [Nat.mul_add, heq_rhs] at h1
  have herr : 2 * w0 * W ≤ 10 * v * (W - 1) * d := by
    have h5 : W ≤ 5 * (W - 1) := by omega
    calc
      2 * w0 * W ≤ 2 * v * W := Nat.mul_le_mul_right W (Nat.mul_le_mul_left 2 hwv)
      _ ≤ 2 * v * (5 * (W - 1)) := Nat.mul_le_mul_left (2 * v) h5
      _ = 10 * v * (W - 1) * 1 := by ring
      _ ≤ 10 * v * (W - 1) * d := Nat.mul_le_mul_left _ hd
  have hineq :
      10 * M * (M^(2 * k) * (w0 * W + A * (W - 1))) + 2 * k * w0 * (10 * M)^(2 * k) ≤
      10 * M * w0 * (10 * M)^(2 * k) := by
    rw [hpow]
    have hfact := Nat.mul_le_mul_left (k * W * M^(2 * k)) herr
    have hgap' : (w0 * W + A * (W - 1)) + (W - 1) * d = w0 * W^2 := hgap
    have hgapM := congrArg (fun x => 10 * M * M^(2 * k) * x) hgap'
    rw [Nat.mul_add] at hgapM
    have hL : k * W * M^(2 * k) * (2 * w0 * W) = 2 * k * w0 * (W^2 * M^(2 * k)) := by ring
    have hR : k * W * M^(2 * k) * (10 * v * (W - 1) * d) =
        10 * M * M^(2 * k) * ((W - 1) * d) := by unfold M; ring
    have hG : 10 * M * M^(2 * k) * (w0 * W^2) = 10 * M * w0 * (W^2 * M^(2 * k)) := by ring
    have hA : 10 * M * M^(2 * k) * (w0 * W + A * (W - 1)) =
        10 * M * (M^(2 * k) * (w0 * W + A * (W - 1))) := by ring
    rw [hL, hR] at hfact
    rw [hA, hG] at hgapM
    omega
  have hcancel : 10 * M * (M^(2 * k) * (w0 * W + A * (W - 1))) ≤ 10 * M * (w0 * P^(2 * k)) := by
    have : 10 * M * w0 * P^(2 * k) = 10 * M * (w0 * P^(2 * k)) := by ring
    omega
  exact Nat.le_of_mul_le_mul_left hcancel (by positivity)

theorem prefix_of_div {a : ℕ → ℕ} {r i x k : ℕ} (hi : r ≤ i) (he : a i = x) :
    Prefixes a r (x / 10^k) := by
  refine ⟨i, hi, ?_⟩
  rcases Nat.eq_zero_or_pos (x / 10^k) with hz | hp
  · simp [hz]
  · rw [he]
    exact quotient_prefix hp (by rfl)

/-- Split level m + k of `Set.range a` into terms in residue class c mod 10^k,
the remaining 10^k - 1 residue classes over earlier prefixes, and the r seed terms. -/
theorem residue_multiple_bound (a : ℕ → ℕ) (r m k c : ℕ) (hc : c < 10^k) :
    (levels (Set.range a) (m + k)).card ≤
      (10^k - 1) * (levels (Prefixes a r) m).card + r +
      (levels (fun x => x ∈ Set.range a ∧ x % 10^k = c) (m + k)).card := by
  let W := 10^k
  have hw : 0 < W := by unfold W; positivity
  let R := (Finset.range W).erase c
  let T := (levels (Prefixes a r) m ×ˢ R).image (fun z => W * z.1 + z.2)
  let U := (Finset.range r).image a
  let B := levels (fun x => x ∈ Set.range a ∧ x % W = c) (m + k)
  have sub : levels (Set.range a) (m + k) ⊆ T ∪ U ∪ B := by
    intro x hx
    obtain ⟨hl, i, hi⟩ := at_level.mp hx
    by_cases hmod : x % W = c
    · exact Finset.mem_union_right _ (at_level.mpr ⟨hl, ⟨i, hi⟩, hmod⟩)
    apply Finset.mem_union_left
    by_cases early : i < r
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr early, hi⟩)
    apply Finset.mem_union_left
    have hq_lt : x / W < 10^m := (Nat.div_lt_iff_lt_mul hw).mpr
      (by unfold W; rw [← pow_add]; exact hl)
    have hmemR : x % W ∈ R := Finset.mem_erase.mpr
      ⟨hmod, Finset.mem_range.mpr (Nat.mod_lt x hw)⟩
    refine Finset.mem_image.mpr ⟨(x / W, x % W), Finset.mem_product.mpr
      ⟨at_level.mpr ⟨hq_lt, prefix_of_div (by omega) hi⟩, hmemR⟩, ?_⟩
    rw [Nat.add_comm, Nat.mod_add_div]
  have hR : R.card = W - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hc), Finset.card_range]
  have hT : T.card ≤ (W - 1) * (levels (Prefixes a r) m).card := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, hR, Nat.mul_comm]
  have hU : U.card ≤ r := Finset.card_image_le.trans (Finset.card_range _).le
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add hT hU)) le_rfl))

/-- A single residue class mod 10^k has at most one element per earlier
prefix (plus the r seed terms). -/
theorem single_class_bound (a : ℕ → ℕ) (r m k c : ℕ) :
    (levels (fun x => x ∈ Set.range a ∧ x % 10^k = c) (m + k)).card ≤
      (levels (Prefixes a r) m).card + r := by
  let W := 10^k
  have hw : 0 < W := by unfold W; positivity
  let T := (levels (Prefixes a r) m).image (fun p => W * p + c)
  let U := (Finset.range r).image a
  have sub : levels (fun x => x ∈ Set.range a ∧ x % W = c) (m + k) ⊆ T ∪ U := by
    intro x hx
    obtain ⟨hl, ⟨i, hi⟩, hmod⟩ := at_level.mp hx
    by_cases early : i < r
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr early, hi⟩)
    apply Finset.mem_union_left
    have hq_lt : x / W < 10^m := (Nat.div_lt_iff_lt_mul hw).mpr
      (by unfold W; rw [← pow_add]; exact hl)
    refine Finset.mem_image.mpr ⟨x / W, at_level.mpr ⟨hq_lt, prefix_of_div (by omega) hi⟩, ?_⟩
    rw [← hmod, Nat.add_comm, Nat.mod_add_div]
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le (Finset.card_image_le.trans (Finset.card_range _).le)))

/-- Omitting one residue class c modulo ANY positive integer q restricts
every prefix fiber mod 10^k (with q ≤ 10^k) to at most 10^k - 1 choices. -/
theorem mod_miss_multiple_bound (a : ℕ → ℕ) (r m k q c N : ℕ)
    (hq : 0 < q) (hc : c < q) (hqW : q ≤ 10^k)
    (miss : ∀ i ≥ N, a i % q ≠ c) :
    (levels (Set.range a) (m + k)).card ≤
      (10^k - 1) * (levels (Prefixes a r) m).card + (r + N) := by
  let W := 10^k
  have hw : 0 < W := by unfold W; positivity
  let bad (p : ℕ) : ℕ := (c + q - (W * p) % q) % q
  have hbad_lt (p : ℕ) : bad p < W := (Nat.mod_lt _ hq).trans_le hqW
  have hbad_mod (p : ℕ) : (W * p + bad p) % q = c := by
    have h1 : (W * p) % q < q := Nat.mod_lt _ hq
    have h2 : (W * p + bad p) % q = ((W * p) % q + (c + q - (W * p) % q)) % q := by
      simp [bad, Nat.add_mod]
    rw [h2, show (W * p) % q + (c + q - (W * p) % q) = c + q by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hc]
  let T := (levels (Prefixes a r) m).biUnion
    (fun p => ((Finset.range W).erase (bad p)).image (fun d => W * p + d))
  let U := (Finset.range (r + N)).image a
  have sub : levels (Set.range a) (m + k) ⊆ T ∪ U := by
    intro x hx
    obtain ⟨hl, i, hi⟩ := at_level.mp hx
    by_cases early : i < r + N
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr early, hi⟩)
    apply Finset.mem_union_left
    have hq_lt : x / W < 10^m := (Nat.div_lt_iff_lt_mul hw).mpr
      (by unfold W; rw [← pow_add]; exact hl)
    have heq_x : W * (x / W) + x % W = x := by rw [Nat.add_comm, Nat.mod_add_div]
    have hd_ne : x % W ≠ bad (x / W) := by
      intro heq
      have := hbad_mod (x / W)
      rw [← heq, heq_x, ← hi] at this
      exact miss i (by omega) this
    refine Finset.mem_biUnion.mpr ⟨x / W, at_level.mpr ⟨hq_lt, prefix_of_div (by omega) hi⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨x % W,
      Finset.mem_erase.mpr ⟨hd_ne, Finset.mem_range.mpr (Nat.mod_lt x hw)⟩, heq_x⟩
  have hT : T.card ≤ (W - 1) * (levels (Prefixes a r) m).card := by
    calc
      T.card ≤ ∑ p ∈ levels (Prefixes a r) m,
          (((Finset.range W).erase (bad p)).image (fun d => W * p + d)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ p ∈ levels (Prefixes a r) m, ((Finset.range W).erase (bad p)).card :=
        Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ = ∑ _p ∈ levels (Prefixes a r) m, (W - 1) := by
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (hbad_lt p)), Finset.card_range]
      _ = (W - 1) * (levels (Prefixes a r) m).card := by
        rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hU : U.card ≤ r + N := Finset.card_image_le.trans (Finset.card_range _).le
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hT hU))

theorem rec_from_level_bound {a : ℕ → ℕ} {r k w0 A C N : ℕ} (cut : Guarded a r)
    (_hk : 0 < k) (hw0 : 0 < w0) (hwA : w0 ≤ 9 * A * k)
    (hstep : ∀ m ≥ N, w0 * (levels (Set.range a) (m + k)).card ≤
      A * (levels (Prefixes a r) m).card + C) :
    let E := 9 * k * (C + w0) + r
    let q := fun n => (levels (Prefixes a r) n).card + E
    ∀ m ≥ N, w0 * q (m + 2 * k) ≤
      w0 * q (m + k) + 9 * A * (∑ j ∈ Finset.range k, q (m + j)) := by
  intro E q m hm
  have hs := prefix_steps cut (m + k) k
  have hsum : w0 * (∑ j ∈ Finset.range k, (levels (Set.range a) (m + k + j)).card) ≤
      A * (∑ j ∈ Finset.range k, (levels (Prefixes a r) (m + j)).card) + k * C := by
    rw [Finset.mul_sum]
    calc
      ∑ j ∈ Finset.range k, w0 * (levels (Set.range a) (m + k + j)).card
          ≤ ∑ j ∈ Finset.range k, (A * (levels (Prefixes a r) (m + j)).card + C) := by
            apply Finset.sum_le_sum
            intro j _
            rw [show m + k + j = (m + j) + k by omega]
            exact hstep (m + j) (by omega)
      _ = A * (∑ j ∈ Finset.range k, (levels (Prefixes a r) (m + j)).card) + k * C := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
              smul_eq_mul]
  have h1 := Nat.mul_le_mul_left w0 hs
  have h2 := Nat.mul_le_mul_left 9 hsum
  have h1eq : w0 * ((levels (Prefixes a r) (m + k)).card +
      9 * ∑ j ∈ Finset.range k, (levels (Set.range a) (m + k + j)).card + 9 * k) =
      w0 * (levels (Prefixes a r) (m + k)).card +
      9 * (w0 * ∑ j ∈ Finset.range k, (levels (Set.range a) (m + k + j)).card) +
      9 * k * w0 := by ring
  have h2eq : 9 * (A * ∑ j ∈ Finset.range k, (levels (Prefixes a r) (m + j)).card + k * C) =
      9 * A * ∑ j ∈ Finset.range k, (levels (Prefixes a r) (m + j)).card + 9 * k * C := by ring
  rw [h1eq] at h1
  rw [h2eq] at h2
  have hp : w0 * (levels (Prefixes a r) (m + 2 * k)).card ≤
      w0 * (levels (Prefixes a r) (m + k)).card +
      9 * A * (∑ j ∈ Finset.range k, (levels (Prefixes a r) (m + j)).card) +
      9 * k * (C + w0) := by
    rw [show m + 2 * k = (m + k) + k by omega]
    have hCE : 9 * k * C + 9 * k * w0 = 9 * k * (C + w0) := by ring
    omega
  have hqsum : ∑ j ∈ Finset.range k, q (m + j) =
      (∑ j ∈ Finset.range k, (levels (Prefixes a r) (m + j)).card) + k * E := by
    simp only [q, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hE1 : 9 * k * (C + w0) ≤ w0 * E :=
    (Nat.le_add_right _ _ : 9 * k * (C + w0) ≤ E).trans (Nat.le_mul_of_pos_left E hw0)
  have hE2 : w0 * E ≤ 9 * A * (k * E) :=
    (Nat.mul_le_mul_right E hwA).trans_eq (by ring)
  have hrew : 9 * A * (∑ j ∈ Finset.range k, q (m + j)) =
      9 * A * (∑ j ∈ Finset.range k, (levels (Prefixes a r) (m + j)).card) + 9 * A * (k * E) := by
    rw [hqsum, Nat.mul_add]
  have hmul_q (n : ℕ) : w0 * q n = w0 * (levels (Prefixes a r) n).card + w0 * E :=
    Nat.mul_add w0 _ E
  rw [hmul_q (m + 2 * k), hmul_q (m + k), hrew]
  calc
    w0 * (levels (Prefixes a r) (m + 2 * k)).card + w0 * E
        ≤ (w0 * (levels (Prefixes a r) (m + k)).card +
            9 * A * (∑ j ∈ Finset.range k, (levels (Prefixes a r) (m + j)).card) +
            9 * k * (C + w0)) + w0 * E := Nat.add_le_add_right hp _
    _ ≤ (w0 * (levels (Prefixes a r) (m + k)).card +
            9 * A * (∑ j ∈ Finset.range k, (levels (Prefixes a r) (m + j)).card) +
            w0 * E) + 9 * A * (k * E) := by
          have := Nat.add_le_add hE1 hE2; omega
    _ = w0 * (levels (Prefixes a r) (m + k)).card + w0 * E +
          (9 * A * (∑ j ∈ Finset.range k, (levels (Prefixes a r) (m + j)).card) + 9 * A * (k * E)) := by
          ring

/-- If residue class c mod 10^k stays at density <= u / v < 1 / 10^k from
cutoff N onward, then `¬ FullGrowth (Set.range a)` with an explicit exponential deficit. -/
theorem rare_ending_not_full_growth {a : ℕ → ℕ} {r k c u v N : ℕ} (cut : Guarded a r)
    (hk : 0 < k) (hc : c < 10^k) (huv : u * 10^k < v)
    (rare : ∀ n ≥ N,
      v * (levels (fun x => x ∈ Set.range a ∧ x % 10^k = c) n).card ≤
      u * (levels (Set.range a) n).card) :
    ¬ FullGrowth (Set.range a) := by
  let W := 10^k
  have hW : 10 ≤ W := by simpa [W] using Nat.pow_le_pow_right (by decide : 0 < 10) hk
  have huv' : u * W < v := huv
  have hgv : u < v := by
    have : u * 1 ≤ u * W := Nat.mul_le_mul_left u (by omega)
    omega
  let g := v - u
  have hg_pos : 0 < g := by unfold g; omega
  let A := v * (W - 1)
  have hgap : (g * W + A * (W - 1)) + (W - 1) * (v - u * W) = g * W^2 := by
    have h1 : (g : ℤ) = (v : ℤ) - u := by omega
    have h2 : ((v - u * W : ℕ) : ℤ) = (v : ℤ) - u * W := by omega
    have h3 : ((W - 1 : ℕ) : ℤ) = (W : ℤ) - 1 := by omega
    have hz : ((g * W + A * (W - 1) + (W - 1) * (v - u * W) : ℕ) : ℤ) =
        ((g * W^2 : ℕ) : ℤ) := by
      unfold A; push_cast; rw [h1, h2, h3]; ring
    exact_mod_cast hz
  have hmargin := margin_of_gap (k := k) (w0 := g) (v := v) (A := A) (d := v - u * W)
    hk (Nat.sub_le v u) (by omega) hgap
  have hwA : g ≤ 9 * A * k := by
    have h1 : g ≤ v := Nat.sub_le v u
    have h2 : v ≤ A := by unfold A; exact Nat.le_mul_of_pos_right v (by omega)
    nlinarith
  have hlevel (m : ℕ) (hm : N ≤ m) :
      g * (levels (Set.range a) (m + k)).card ≤ A * (levels (Prefixes a r) m).card + v * r := by
    have h1 := Nat.mul_le_mul_left v (residue_multiple_bound a r m k c hc)
    have h2 : v * (levels (fun x => x ∈ Set.range a ∧ x % W = c) (m + k)).card ≤
        u * (levels (Set.range a) (m + k)).card := rare (m + k) (by omega)
    have h3 : g * (levels (Set.range a) (m + k)).card + u * (levels (Set.range a) (m + k)).card =
        v * (levels (Set.range a) (m + k)).card := by
      rw [← Nat.add_mul, show g + u = v by unfold g; omega]
    have h4 : v * ((W - 1) * (levels (Prefixes a r) m).card + r +
        (levels (fun x => x ∈ Set.range a ∧ x % W = c) (m + k)).card) =
        A * (levels (Prefixes a r) m).card + v * r +
        v * (levels (fun x => x ∈ Set.range a ∧ x % W = c) (m + k)).card := by
      unfold A; ring
    change v * (levels (Set.range a) (m + k)).card ≤
      v * ((W - 1) * (levels (Prefixes a r) m).card + r +
        (levels (fun x => x ∈ Set.range a ∧ x % W = c) (m + k)).card) at h1
    rw [h4] at h1
    omega
  have hrec := rec_from_level_bound cut hk hg_pos hwA hlevel
  let E := 9 * k * (v * r + g) + r
  let q := fun n => (levels (Prefixes a r) n).card + E
  let M := k * v * W
  have hM : 0 < M := Nat.mul_pos (Nat.mul_pos hk (by omega)) (by omega)
  have hmono : Monotone q := fun _ _ h => Nat.add_le_add_right (level_mono _ h) E
  have hqbound := weighted_exp_bound hmono hk hg_pos hM hrec hmargin
  let K := M^(N + 2 * k) * q (N + 2 * k)
  have hE_pos : 0 < E := by
    have : 0 < 9 * k * (v * r + g) := Nat.mul_pos (by omega) (by omega)
    unfold E; omega
  have hK : 0 < K := Nat.mul_pos (Nat.pow_pos hM) (Nat.add_pos_right _ hE_pos)
  apply exp_bound_not_full_growth hM hK
  intro n
  have hcov : (levels (Set.range a) n).card ≤ q n := by
    have h1 := cover_terms a r n
    have h2 : r ≤ E := Nat.le_add_left _ _
    dsimp only [q]; omega
  exact (Nat.mul_le_mul_left (M^n) hcov).trans (hqbound n)

/-- Full power-scale growth forces every residue class c mod 10^k to
exceed any rational proportion u/v < 1/10^k at arbitrarily large cutoffs. -/
theorem full_growth_limsup_residue {a : ℕ → ℕ} {r : ℕ} (cut : Guarded a r)
    (hfull : FullGrowth (Set.range a)) {k c u v : ℕ}
    (hk : 0 < k) (hc : c < 10^k) (huv : u * 10^k < v) (N : ℕ) :
    ∃ n ≥ N, u * (levels (Set.range a) n).card <
      v * (levels (fun x => x ∈ Set.range a ∧ x % 10^k = c) n).card := by
  by_contra! h
  exact rare_ending_not_full_growth cut hk hc huv h hfull

/-- If residue class c mod 10^k stays at density >= u / v > 1 / 10^k from
cutoff N onward, then `¬ FullGrowth (Set.range a)`. -/
theorem dense_ending_not_full_growth {a : ℕ → ℕ} {r k c u v N : ℕ} (cut : Guarded a r)
    (hk : 0 < k) (hvu : v < u * 10^k)
    (dense : ∀ n ≥ N,
      u * (levels (Set.range a) n).card ≤
      v * (levels (fun x => x ∈ Set.range a ∧ x % 10^k = c) n).card) :
    ¬ FullGrowth (Set.range a) := by
  by_cases huv : v < u
  · intro hfull
    let b := 2 * (N + 1)
    obtain ⟨t, ht⟩ := hfull b (by unfold b; omega)
    have ht_pos : 0 < t := by
      by_contra! hz; have he : t = 0 := by omega
      rw [he] at ht
      have h0 := ht {0} (by intro x hx _; simp at hx; simp [hx])
      simp at h0
    have hle_pow : b^t ≤ 10^(b * t) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_pow_self (by decide : 1 < 10)).le t
    have hpos : 0 < (levels (Set.range a) (max N (b * t))).card := by
      have h1 := ht (levels (Set.range a) (b * t))
        (fun x hx hf => at_level.mpr ⟨hx.trans_le hle_pow, hf⟩)
      have h2 := level_mono (Set.range a) (le_max_right N (b * t))
      omega
    have hsub : (levels (fun x => x ∈ Set.range a ∧ x % 10^k = c) (max N (b * t))).card ≤
        (levels (Set.range a) (max N (b * t))).card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨hl, hm, _⟩ := at_level.mp hx
      exact at_level.mpr ⟨hl, hm⟩
    have hd := dense (max N (b * t)) (le_max_left _ _)
    have := Nat.mul_le_mul_left v hsub
    nlinarith
  have huv_le : u ≤ v := Nat.le_of_not_lt huv
  let W := 10^k
  have hW : 10 ≤ W := by simpa [W] using Nat.pow_le_pow_right (by decide : 0 < 10) hk
  have hvu' : v < u * W := hvu
  have hu_pos : 0 < u := by
    by_contra! hz
    have hu0 : u = 0 := by omega
    rw [hu0, Nat.zero_mul] at hvu'
    omega
  have hgap : (u * W + v * (W - 1)) + (W - 1) * (u * W - v) = u * W^2 := by
    have h1 : ((u * W - v : ℕ) : ℤ) = (u : ℤ) * W - v := by omega
    have h2 : ((W - 1 : ℕ) : ℤ) = (W : ℤ) - 1 := by omega
    have hz : ((u * W + v * (W - 1) + (W - 1) * (u * W - v) : ℕ) : ℤ) =
        ((u * W^2 : ℕ) : ℤ) := by
      push_cast; rw [h1, h2]; ring
    exact_mod_cast hz
  have hmargin := margin_of_gap (k := k) (w0 := u) (v := u) (A := v) (d := u * W - v)
    hk le_rfl (by omega) hgap
  have hwA : u ≤ 9 * v * k := by nlinarith
  have hlevel (m : ℕ) (hm : N ≤ m) :
      u * (levels (Set.range a) (m + k)).card ≤ v * (levels (Prefixes a r) m).card + v * r := by
    have h1 := dense (m + k) (by omega)
    have h2 := Nat.mul_le_mul_left v (single_class_bound a r m k c)
    rw [Nat.mul_add] at h2
    exact h1.trans h2
  have hrec := rec_from_level_bound cut hk hu_pos hwA hlevel
  let E := 9 * k * (v * r + u) + r
  let q := fun n => (levels (Prefixes a r) n).card + E
  let M := k * u * W
  have hM : 0 < M := by unfold M; positivity
  have hmono : Monotone q := fun _ _ h => Nat.add_le_add_right (level_mono _ h) E
  have hqbound := weighted_exp_bound hmono hk hu_pos hM hrec hmargin
  let K := M^(N + 2 * k) * q (N + 2 * k)
  have hE_pos : 0 < E := by unfold E; positivity
  have hK : 0 < K := Nat.mul_pos (Nat.pow_pos hM) (Nat.add_pos_right _ hE_pos)
  apply exp_bound_not_full_growth hM hK
  intro n
  have hcov : (levels (Set.range a) n).card ≤ q n := by
    have h1 := cover_terms a r n
    have h2 : r ≤ E := Nat.le_add_left _ _
    dsimp only [q]; omega
  exact (Nat.mul_le_mul_left (M^n) hcov).trans (hqbound n)

/-- Full power-scale growth forces every residue class c mod 10^k to
fall below any rational proportion u/v > 1/10^k at arbitrarily large cutoffs. -/
theorem full_growth_liminf_residue {a : ℕ → ℕ} {r : ℕ} (cut : Guarded a r)
    (hfull : FullGrowth (Set.range a)) {k c u v : ℕ}
    (hk : 0 < k) (hvu : v < u * 10^k) (N : ℕ) :
    ∃ n ≥ N, v * (levels (fun x => x ∈ Set.range a ∧ x % 10^k = c) n).card <
      u * (levels (Set.range a) n).card := by
  by_contra! h
  exact dense_ending_not_full_growth cut hk hvu h hfull

theorem not_full_growth_of_missing_ending {a : ℕ → ℕ} {r k c N : ℕ} (cut : Guarded a r)
    (hk : 0 < k) (hc : c < 10^k) (miss : ∀ i ≥ N, a i % 10^k ≠ c) :
    ¬ FullGrowth (Set.range a) := by
  intro hfull
  let M := 2 * 10^k * N + 1
  let b := M + 2
  obtain ⟨t, ht⟩ := hfull b (by unfold b; omega)
  have ht_pos : 0 < t := by
    by_contra! hz; have he : t = 0 := by omega
    rw [he] at ht
    have h0 := ht {0} (by intro x hx _; simp at hx; simp [hx])
    simp at h0
  have hle_pow : b^t ≤ 10^(b * t) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_pow_self (by decide : 1 < 10)).le t
  have hbig : M < (levels (Set.range a) (b * t)).card := by
    have h1 := ht (levels (Set.range a) (b * t))
      (fun x hx hf => at_level.mpr ⟨hx.trans_le hle_pow, hf⟩)
    have h2 : M + 1 ≤ (M + 1)^t := Nat.le_self_pow ht_pos.ne' (M + 1)
    have hb1 : b - 1 = M + 1 := by unfold b; omega
    rw [hb1] at h1
    omega
  have hfew (n : ℕ) : (levels (fun x => x ∈ Set.range a ∧ x % 10^k = c) n).card ≤ N := by
    have sub : levels (fun x => x ∈ Set.range a ∧ x % 10^k = c) n ⊆
        (Finset.range N).image a := by
      intro x hx
      obtain ⟨_, ⟨i, hi⟩, hmod⟩ := at_level.mp hx
      refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr ?_, hi⟩
      by_contra! hge
      exact miss i hge (hi.symm ▸ hmod)
    exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (Finset.card_range _).le)
  have hrare : ∀ n ≥ b * t,
      (2 * 10^k) * (levels (fun x => x ∈ Set.range a ∧ x % 10^k = c) n).card ≤
      1 * (levels (Set.range a) n).card := by
    intro n hn
    have h1 := Nat.mul_le_mul_left (2 * 10^k) (hfew n)
    have h2 := hbig.le.trans (level_mono (Set.range a) hn)
    unfold M at h2; omega
  exact rare_ending_not_full_growth cut hk hc (by omega : 1 * 10^k < 2 * 10^k) hrare hfull

theorem not_full_growth_of_missing_mod {a : ℕ → ℕ} {r q c N : ℕ} (cut : Guarded a r)
    (hq : 0 < q) (hc : c < q) (miss : ∀ i ≥ N, a i % q ≠ c) :
    ¬ FullGrowth (Set.range a) := by
  let k := q
  have hk : 0 < k := hq
  let W := 10^k
  have hW : 10 ≤ W := by simpa [W] using Nat.pow_le_pow_right (by decide : 0 < 10) hk
  have hqW : q ≤ W := (Nat.lt_pow_self (by decide : 1 < 10)).le
  have hgap : (1 * W + (W - 1) * (W - 1)) + (W - 1) * 1 = 1 * W^2 := by
    have h1 : ((W - 1 : ℕ) : ℤ) = (W : ℤ) - 1 := by omega
    have hz : ((1 * W + (W - 1) * (W - 1) + (W - 1) * 1 : ℕ) : ℤ) = ((1 * W^2 : ℕ) : ℤ) := by
      push_cast; rw [h1]; ring
    exact_mod_cast hz
  have hmargin := margin_of_gap (k := k) (w0 := 1) (v := 1) (A := W - 1) (d := 1)
    hk le_rfl le_rfl hgap
  have hwA : 1 ≤ 9 * (W - 1) * k := by nlinarith
  have hlevel (m : ℕ) (_ : 0 ≤ m) :
      1 * (levels (Set.range a) (m + k)).card ≤
        (W - 1) * (levels (Prefixes a r) m).card + (r + N) := by
    simpa only [Nat.one_mul] using mod_miss_multiple_bound a r m k q c N hq hc hqW miss
  have hrec := rec_from_level_bound cut hk (by decide : 0 < 1) hwA hlevel
  let E := 9 * k * ((r + N) + 1) + r
  let qf := fun n => (levels (Prefixes a r) n).card + E
  let M := k * 1 * W
  have hM : 0 < M := by unfold M; positivity
  have hmono : Monotone qf := fun _ _ h => Nat.add_le_add_right (level_mono _ h) E
  have hqbound := weighted_exp_bound hmono hk (by decide : 0 < 1) hM hrec hmargin
  let K := M^(0 + 2 * k) * qf (0 + 2 * k)
  have hE_pos : 0 < E := by unfold E; positivity
  have hK : 0 < K := Nat.mul_pos (Nat.pow_pos hM) (Nat.add_pos_right _ hE_pos)
  apply exp_bound_not_full_growth hM hK
  intro n
  have hcov : (levels (Set.range a) n).card ≤ qf n := by
    have h1 := cover_terms a r n
    have h2 : r ≤ E := Nat.le_add_left _ _
    dsimp only [qf]; omega
  exact (Nat.mul_le_mul_left (M^n) hcov).trans (hqbound n)

/-- Full power-scale growth of a guarded stream forces EVERY residue
class modulo ANY positive integer q to recur arbitrarily late. -/
theorem full_growth_to_all_mod {a : ℕ → ℕ} {r : ℕ} (cut : Guarded a r)
    (hfull : FullGrowth (Set.range a)) {q c : ℕ} (hq : 0 < q) (hc : c < q) (N : ℕ) :
    ∃ i ≥ N, a i % q = c := by
  by_contra! miss
  exact not_full_growth_of_missing_mod cut hq hc miss hfull

/-- Full power-scale growth of a guarded stream forces every finite
decimal ending to recur arbitrarily late. -/
theorem full_growth_to_all_endings {a : ℕ → ℕ} {r : ℕ} (cut : Guarded a r)
    (hfull : FullGrowth (Set.range a)) : AllEndings a := by
  intro k c hc N
  exact full_growth_to_all_mod cut hfull (by positivity) hc N

/-- For the greedy A301743 stream, full power-scale growth implies
every finite decimal word appears (disjunctivity). -/
theorem greedy_full_growth_to_disjunctive {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (hfull : FullGrowth (Set.range a)) : Disjunctive a := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  have cut : Guarded a 12 := fun _ hi _ _ _ hm hd he =>
    OMA.R_oeis_a301743_R1_H2_R1_H2_R1.guarded_cut ha hv hi hm hd he
  exact (words_iff_endings ha).mpr (full_growth_to_all_endings cut hfull)

theorem greedy_full_growth_failure_everywhere {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (hfull : FullGrowth (Set.range a)) {m : ℕ} (hm : 0 < m) (miss : ¬ ∃ i, a i = m)
    (k c N : ℕ) (hc : c < 10^k) :
    ∃ x ≥ N, Loss (fun y => y = 0 ∨ y ∈ Set.range a) x ∧ x % 10^k = c :=
  failure_everywhere ha (terms_between a) (greedy_full_growth_to_disjunctive ha hfull)
    hm miss k c N hc

end Sum301.ZeroCost
