import MissingEnding
import OMAReductions.R_oeis_a301743_R1_H2_R2

/-!
# Full power-scale growth and 1/q density bounds in every arithmetic progression
Liuning Peng (@Magicalliuning), with Antigravity (2026-12-29).
Strengthens MissingEnding.lean from powers of ten to arbitrary positive moduli q,
upgrades eventual recurrence to FullGrowth in every residue class and every decimal
subword class, and bridges FullGrowth directly into Window.lean's H1 growth condition.
-/

namespace Sum301.ModDensity
open OMA.S_oeis_a301743 Sum301.ZeroCost
open scoped Classical

/-- If `a` is partitioned into a union of two sets and one lacks FullGrowth,
the difference retains FullGrowth. -/
theorem full_growth_sdiff_of_not {S G : ℕ → Prop} (hS : FullGrowth S)
    (hG : ¬ FullGrowth G) : FullGrowth (fun x => S x ∧ ¬ G x) := by
  by_contra hD
  obtain ⟨K1, hK1⟩ := dilute hG 2 (by decide)
  obtain ⟨K2, hK2⟩ := dilute hD 2 (by decide)
  have hbad : ¬ FullGrowth S := by
    intro hfull
    let D := max (max K1 K2) 2
    obtain ⟨j, hj, hbig⟩ := beats_linear hfull D 1 (by unfold D; omega)
    have hsub : below S (D^j) ⊆ below G (D^j) ∪ below (fun x => S x ∧ ¬ G x) (D^j) := by
      intro x hx
      simp only [below, Finset.mem_filter] at hx
      by_cases hxG : G x
      · exact Finset.mem_union_left _ (by simp only [below, Finset.mem_filter]; exact ⟨hx.1, hxG⟩)
      · exact Finset.mem_union_right _ (by simp only [below, Finset.mem_filter]; exact ⟨hx.1, hx.2, hxG⟩)
    have h1 := hK1 D (by unfold D; omega) j hj
    have h2 := hK2 D (by unfold D; omega) j hj
    have hcard : (below S (D^j)).card ≤ (D - 1)^j := by
      have hu := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
    have hge : (D - 1)^j ≤ (1 + 1 * j) * (D - 1)^j :=
      Nat.le_mul_of_pos_left _ (by omega)
    exact (hcard.trans hge).not_gt hbig
  exact hbad hS

/-- Margin lemma with an extra unit slack for an inhomogeneous sub-exponential term.
Works for ANY `M ≥ k * v * 10^k`. -/
theorem margin_of_gap_slack {k w0 v A d M : ℕ} (hk : 0 < k) (hwv : w0 ≤ v) (hd : 1 ≤ d)
    (hgap : (w0 * 10^k + A * (10^k - 1)) + (10^k - 1) * d = w0 * (10^k)^2)
    (hM_ge : k * v * 10^k ≤ M) :
    M^(2 * k) * (w0 * 10^k + A * (10^k - 1) + 1) ≤
      w0 * (10 * M - 1)^(2 * k) := by
  let W := 10^k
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
  have hM : 0 < M := lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos hk hv_pos) (by omega)) hM_ge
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
  have hkwW : k * w0 * W ≤ M :=
    (Nat.mul_le_mul_right W (Nat.mul_le_mul_left k hwv)).trans hM_ge
  have herr1 : 2 * k * w0 * W^2 ≤ 3 * M * ((W - 1) * d) := by
    have hW3 : 2 * W ≤ 3 * (W - 1) := by omega
    calc
      2 * k * w0 * W^2 = (k * w0 * W) * (2 * W) := by ring
      _ ≤ M * (3 * (W - 1)) := Nat.mul_le_mul hkwW hW3
      _ = 3 * M * (W - 1) * 1 := by ring
      _ ≤ 3 * M * (W - 1) * d := Nat.mul_le_mul_left _ hd
      _ = 3 * M * ((W - 1) * d) := by ring
  have herr2 : 10 * M ≤ 2 * M * ((W - 1) * d) := by
    have hW5 : 5 ≤ (W - 1) * d :=
      (by omega : 5 ≤ W - 1).trans (Nat.le_mul_of_pos_right _ (by omega))
    calc
      10 * M = 2 * M * 5 := by ring
      _ ≤ 2 * M * ((W - 1) * d) := Nat.mul_le_mul_left _ hW5
  have hineq :
      10 * M * (M^(2 * k) * (w0 * W + A * (W - 1) + 1)) + 2 * k * w0 * (10 * M)^(2 * k) ≤
      10 * M * w0 * (10 * M)^(2 * k) := by
    rw [hpow]
    have hsum : 10 * M + 2 * k * w0 * W^2 ≤ 10 * M * ((W - 1) * d) := by
      calc
        10 * M + 2 * k * w0 * W^2
            ≤ 2 * M * ((W - 1) * d) + 3 * M * ((W - 1) * d) := Nat.add_le_add herr2 herr1
        _ = 5 * M * ((W - 1) * d) := by ring
        _ ≤ 10 * M * ((W - 1) * d) := by
              calc
                5 * M * ((W - 1) * d) = 5 * (M * ((W - 1) * d)) := by ring
                _ ≤ 10 * (M * ((W - 1) * d)) := Nat.mul_le_mul_right _ (by decide)
                _ = 10 * M * ((W - 1) * d) := by ring
    have hfact := Nat.mul_le_mul_left (M^(2 * k)) hsum
    have hgap' : (w0 * W + A * (W - 1)) + (W - 1) * d = w0 * W^2 := hgap
    have hgapM := congrArg (fun x => 10 * M * M^(2 * k) * x) hgap'
    rw [Nat.mul_add] at hgapM
    have h1 : 10 * M * (M^(2 * k) * (w0 * W + A * (W - 1) + 1)) =
        10 * M * M^(2 * k) * (w0 * W + A * (W - 1)) + M^(2 * k) * (10 * M) := by ring
    have h2 : 2 * k * w0 * (W^2 * M^(2 * k)) = M^(2 * k) * (2 * k * w0 * W^2) := by ring
    have h3 : 10 * M * w0 * (W^2 * M^(2 * k)) = 10 * M * M^(2 * k) * (w0 * W^2) := by ring
    have h4 : M^(2 * k) * (10 * M * ((W - 1) * d)) = 10 * M * M^(2 * k) * ((W - 1) * d) := by ring
    rw [h1, h2, h3]
    calc
      10 * M * M^(2 * k) * (w0 * W + A * (W - 1)) + M^(2 * k) * (10 * M) +
          M^(2 * k) * (2 * k * w0 * W^2)
          = 10 * M * M^(2 * k) * (w0 * W + A * (W - 1)) +
            (M^(2 * k) * (10 * M) + M^(2 * k) * (2 * k * w0 * W^2)) := by ring
      _ ≤ 10 * M * M^(2 * k) * (w0 * W + A * (W - 1)) +
            10 * M * M^(2 * k) * ((W - 1) * d) := Nat.add_le_add_left (by rwa [Nat.mul_add, h4] at hfact) _
      _ = 10 * M * M^(2 * k) * (w0 * W^2) := hgapM
  have hcancel : 10 * M * (M^(2 * k) * (w0 * W + A * (W - 1) + 1)) ≤ 10 * M * (w0 * P^(2 * k)) := by
    have : 10 * M * w0 * P^(2 * k) = 10 * M * (w0 * P^(2 * k)) := by ring
    omega
  exact Nat.le_of_mul_le_mul_left hcancel (by positivity)

/-- Inhomogeneous version of `weighted_exp_bound` allowing an extra term `f`
with exponential ratio at most `(10*M - 1) / M`. -/
theorem weighted_exp_bound_inhom {q f : ℕ → ℕ} (mono : Monotone q)
    {k w0 A M N K0 : ℕ} (hk : 0 < k) (hw0 : 0 < w0) (hM : 0 < M)
    (hrec : ∀ m ≥ N, w0 * q (m + 2 * k) ≤
      w0 * q (m + k) + 9 * A * (∑ j ∈ Finset.range k, q (m + j)) +
      9 * (∑ j ∈ Finset.range k, f (m + k + j)))
    (hf : ∀ n : ℕ, M^n * f n ≤ K0 * (10 * M - 1)^n)
    (hmargin : M^(2 * k) * (w0 * 10^k + A * (10^k - 1) + 1) ≤
      w0 * (10 * M - 1)^(2 * k)) :
    let P := 10 * M - 1
    let K := max (M^(N + 2 * k) * q (N + 2 * k)) (9 * k * 10^(2 * k) * K0)
    ∀ n : ℕ, M^n * q n ≤ K * P^n := by
  intro P K n
  have hP : 0 < P := by unfold P; omega
  have hP10 : P ≤ 10 * M := Nat.sub_le _ _
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n < N + 2 * k
    · calc
        M^n * q n ≤ M^(N + 2 * k) * q (N + 2 * k) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right hM hlt.le) (mono hlt.le)
        _ ≤ K * 1 := by simp only [Nat.mul_one]; exact le_max_left _ _
        _ ≤ K * P^n := Nat.mul_le_mul_left K (Nat.one_le_pow _ _ hP)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 2 * k ≤ n by omega)
      have hmN : N ≤ m := by omega
      rw [Nat.add_comm]
      have hmul : M^(m + 2 * k) * (w0 * q (m + 2 * k)) ≤
          M^(m + 2 * k) * (w0 * q (m + k)) +
          M^(m + 2 * k) * (9 * A * ∑ j ∈ Finset.range k, q (m + j)) +
          M^(m + 2 * k) * (9 * ∑ j ∈ Finset.range k, f (m + k + j)) := by
        simpa [Nat.mul_add, Nat.add_assoc] using Nat.mul_le_mul_left (M^(m + 2 * k)) (hrec m hmN)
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
      have ht3 : M^(m + 2 * k) * (9 * ∑ j ∈ Finset.range k, f (m + k + j)) =
          9 * ∑ j ∈ Finset.range k, M^(k - j) * (M^(m + k + j) * f (m + k + j)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        have hjk : j < k := Finset.mem_range.mp hj
        rw [show m + 2 * k = (k - j) + (m + k + j) by omega, pow_add]; ring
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
      have hb3 : 9 * ∑ j ∈ Finset.range k, M^(k - j) * (M^(m + k + j) * f (m + k + j)) ≤
          K * P^m * M^(2 * k) := by
        have hs : ∑ j ∈ Finset.range k, M^(k - j) * (M^(m + k + j) * f (m + k + j)) ≤
            ∑ _j ∈ Finset.range k, K0 * P^m * (10^(2 * k) * M^(2 * k)) := by
          apply Finset.sum_le_sum
          intro j hj
          have hjk : j < k := Finset.mem_range.mp hj
          have hPkj : P^(k + j) ≤ 10^(2 * k) * M^(k + j) := by
            calc
              P^(k + j) ≤ (10 * M)^(k + j) := Nat.pow_le_pow_left hP10 (k + j)
              _ = 10^(k + j) * M^(k + j) := mul_pow 10 M (k + j)
              _ ≤ 10^(2 * k) * M^(k + j) :=
                    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega))
          calc
            M^(k - j) * (M^(m + k + j) * f (m + k + j))
                ≤ M^(k - j) * (K0 * P^(m + k + j)) :=
                  Nat.mul_le_mul_left _ (hf (m + k + j))
            _ = K0 * P^m * (M^(k - j) * P^(k + j)) := by
                  rw [show m + k + j = m + (k + j) by omega, pow_add]; ring
            _ ≤ K0 * P^m * (M^(k - j) * (10^(2 * k) * M^(k + j))) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hPkj)
            _ = K0 * P^m * (10^(2 * k) * (M^(k - j) * M^(k + j))) := by ring
            _ = K0 * P^m * (10^(2 * k) * M^(2 * k)) := by
                  rw [← pow_add, show (k - j) + (k + j) = 2 * k by omega]
        have hK0 : 9 * k * 10^(2 * k) * K0 ≤ K := le_max_right _ _
        calc
          9 * ∑ j ∈ Finset.range k, M^(k - j) * (M^(m + k + j) * f (m + k + j))
              ≤ 9 * ∑ _j ∈ Finset.range k, K0 * P^m * (10^(2 * k) * M^(2 * k)) :=
                Nat.mul_le_mul_left _ hs
          _ = (9 * k * 10^(2 * k) * K0) * P^m * M^(2 * k) := by
                rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
          _ ≤ K * P^m * M^(2 * k) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK0)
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
      rw [ht0, ht1, ht2, ht3] at hmul
      apply Nat.le_of_mul_le_mul_left _ hw0
      calc
        w0 * (M^(m + 2 * k) * q (m + 2 * k))
            ≤ K * P^m * (w0 * (M^k * P^k)) +
              K * P^m * (9 * A * ∑ j ∈ Finset.range k, M^(2 * k - j) * P^j) +
              K * P^m * M^(2 * k) :=
              hmul.trans (Nat.add_le_add (Nat.add_le_add hb1 hb2) hb3)
        _ = K * P^m * (w0 * (M^k * P^k) + 9 * A * ∑ j ∈ Finset.range k, M^(2 * k - j) * P^j +
              M^(2 * k)) := by ring
        _ ≤ K * P^m * (M^(2 * k) * (w0 * 10^k) + M^(2 * k) * (A * (10^k - 1)) + M^(2 * k)) :=
              Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add hfac1 hfac2) _)
        _ = K * P^m * (M^(2 * k) * (w0 * 10^k + A * (10^k - 1) + 1)) := by ring
        _ ≤ K * P^m * (w0 * P^(2 * k)) := Nat.mul_le_mul_left _ hmargin
        _ = w0 * (K * P^(m + 2 * k)) := by rw [pow_add]; ring

/-- Any set lacking FullGrowth satisfies an explicit exponential bound at every
sufficiently large multiplier M. -/
theorem not_full_growth_exp_bound {G : ℕ → Prop} (hG : ¬ FullGrowth G) :
    ∃ M0 K0 : ℕ, ∀ M ≥ M0, ∀ n : ℕ,
      M^n * (levels G n).card ≤ K0 * (10 * M - 1)^n := by
  obtain ⟨Kd, hKd⟩ := dilute hG 1 (by decide)
  let t := max 1 Kd
  have ht_pos : 0 < t := Nat.lt_of_lt_of_le (by decide : 0 < 1) (le_max_left _ _)
  have h10t_ge : Kd ≤ 10^t := (le_max_right _ _).trans (Nat.lt_pow_self (by decide : 1 < 10)).le
  refine ⟨t * 10^(t - 1), 10^t - 1, ?_⟩
  intro M hM n
  have hP_ge : M ≤ 10 * M - 1 := by omega
  have hbase : M^t * (10^t - 1) ≤ (10 * M - 1)^t := by
    have hM_pos : 0 < M := lt_of_lt_of_le (Nat.mul_pos ht_pos (by positivity)) hM
    have hbl := binom_lower (10 * M) t (by positivity)
    have hpow : (10 * M)^t = M^t * 10^t := by rw [mul_pow, Nat.mul_comm]
    have hterm : t * (10 * M)^(t - 1) ≤ M^t := by
      calc
        t * (10 * M)^(t - 1) = (t * 10^(t - 1)) * M^(t - 1) := by
          rw [mul_pow]; ring
        _ ≤ M * M^(t - 1) := Nat.mul_le_mul_right _ hM
        _ = M^t := by rw [← pow_succ', show t - 1 + 1 = t by omega]
    have h10t_pos : 1 ≤ 10^t := Nat.one_le_pow _ _ (by decide)
    have hsplit : M^t * (10^t - 1) + M^t = M^t * 10^t := by
      have hsucc : (10^t - 1) + 1 = 10^t := by omega
      calc
        M^t * (10^t - 1) + M^t = M^t * ((10^t - 1) + 1) := by ring
        _ = M^t * 10^t := by rw [hsucc]
    rw [hpow] at hbl
    omega
  have hcap : (levels G n).card ≤ (10^t - 1)^(n / t + 1) := by
    have hle : n ≤ t * (n / t + 1) := by
      have eq := Nat.mod_add_div n t
      have bound := Nat.mod_lt n ht_pos
      rw [Nat.mul_succ]; omega
    have hm := level_mono G hle
    have hpow_eq : (10^t)^(n / t + 1) = 10^(t * (n / t + 1)) := (pow_mul 10 t _).symm
    have h1 := hKd (10^t) h10t_ge (n / t + 1) (Nat.succ_pos _)
    simp only [one_mul, below, hpow_eq] at h1
    exact hm.trans h1
  have hdecomp : n = t * (n / t) + n % t := by
    have := Nat.mod_add_div n t; omega
  calc
    M^n * (levels G n).card
        ≤ M^n * (10^t - 1)^(n / t + 1) := Nat.mul_le_mul_left _ hcap
    _ = (10^t - 1) * (M^t * (10^t - 1))^(n / t) * M^(n % t) := by
          have h1 : M^n = M^(t * (n / t) + n % t) := by rw [← hdecomp]
          rw [h1, pow_add, pow_mul, pow_succ, mul_pow]; ring
    _ ≤ (10^t - 1) * ((10 * M - 1)^t)^(n / t) * (10 * M - 1)^(n % t) := by
          apply Nat.mul_le_mul
          · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)
          · exact Nat.pow_le_pow_left hP_ge _
    _ = (10^t - 1) * (10 * M - 1)^n := by
          rw [← pow_mul, Nat.mul_assoc, ← pow_add, ← hdecomp]

/-- In every residue fiber `W*p + d` (`0 ≤ d < W`), the number of residues
hitting `c mod q` lies between `W / q` and `W / q + 1`. -/
theorem mod_fiber_card_bounds (W p q c : ℕ) (hq : 0 < q) (hc : c < q) :
    let H := (Finset.range W).filter (fun d => (W * p + d) % q = c)
    W / q ≤ H.card ∧ H.card ≤ W / q + 1 := by
  intro H
  let r0 := (c + q - (W * p) % q) % q
  have hr0_lt : r0 < q := Nat.mod_lt _ hq
  have hr0_mod : (W * p + r0) % q = c := by
    have h1 : (W * p) % q < q := Nat.mod_lt _ hq
    have h2 : (W * p + r0) % q = ((W * p) % q + (c + q - (W * p) % q)) % q := by
      simp [r0, Nat.add_mod]
    rw [h2, show (W * p) % q + (c + q - (W * p) % q) = c + q by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hc]
  constructor
  · let f : ℕ → ℕ := fun j => j * q + r0
    have hsub : (Finset.range (W / q)).image f ⊆ H := by
      intro d hd
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
      have hj_lt : j < W / q := Finset.mem_range.mp hj
      have hmul : (j + 1) * q ≤ (W / q) * q := Nat.mul_le_mul_right q hj_lt
      have hdiv : (W / q) * q ≤ W := Nat.div_mul_le_self W q
      have hlt : f j < W := by
        dsimp only [f]; rw [Nat.add_mul, one_mul] at hmul; omega
      have hmod : (W * p + f j) % q = c := by
        dsimp only [f]
        rw [show W * p + (j * q + r0) = (W * p + r0) + j * q by ring,
          Nat.add_mul_mod_self_right, hr0_mod]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hmod⟩
    have hinj : Function.Injective f := by
      intro i j heq
      dsimp only [f] at heq
      have h1 := congrArg (· / q) heq
      have hdi : (i * q + r0) / q = i := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hr0_lt, Nat.zero_add]
      have hdj : (j * q + r0) / q = j := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hr0_lt, Nat.zero_add]
      rwa [hdi, hdj] at h1
    calc
      W / q = (Finset.range (W / q)).card := (Finset.card_range _).symm
      _ = ((Finset.range (W / q)).image f).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ H.card := Finset.card_le_card hsub
  · have hsub : H.image (· / q) ⊆ Finset.range (W / q + 1) := by
      intro z hz
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hz
      have hdW : d < W := Finset.mem_range.mp (Finset.mem_filter.mp hd).1
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hdW.le))
    have hinj : Set.InjOn (· / q) ↑H := by
      intro d1 hd1 d2 hd2 hdiv
      have hm1 : (W * p + d1) % q = c := (Finset.mem_filter.mp hd1).2
      have hm2 : (W * p + d2) % q = c := (Finset.mem_filter.mp hd2).2
      have hmod_eq : d1 % q = d2 % q := by
        have hlt1 : d1 % q < q := Nat.mod_lt _ hq
        have hlt2 : d2 % q < q := Nat.mod_lt _ hq
        have hltp : (W * p) % q < q := Nat.mod_lt _ hq
        have hcong : ((W * p) % q + d1 % q) % q = ((W * p) % q + d2 % q) % q := by
          rw [← Nat.add_mod, ← Nat.add_mod, hm1, hm2]
        have hred (a b : ℕ) (ha : a < q) (hb : b < q) :
            (a + b) % q = if a + b < q then a + b else a + b - q := by
          split_ifs with h
          · exact Nat.mod_eq_of_lt h
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hred _ _ hltp hlt1, hred _ _ hltp hlt2] at hcong
        split_ifs at hcong <;> omega
      have eq1 := Nat.mod_add_div d1 q
      have eq2 := Nat.mod_add_div d2 q
      have hdiv' : d1 / q = d2 / q := hdiv
      rw [hmod_eq, hdiv'] at eq1
      exact eq1.symm.trans eq2
    calc
      H.card = (H.image (· / q)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (W / q + 1)).card := Finset.card_le_card hsub
      _ = W / q + 1 := Finset.card_range _

/-- Split level m + k of `Set.range a` into terms in `c mod q`, the remaining
residues (at most `10^k - 10^k / q` per prefix), and the `r` seed terms. -/
theorem mod_residue_multiple_bound (a : ℕ → ℕ) (r m k q c : ℕ) (hq : 0 < q) (hc : c < q) :
    (levels (Set.range a) (m + k)).card ≤
      (10^k - 10^k / q) * (levels (Prefixes a r) m).card + r +
      (levels (fun x => x ∈ Set.range a ∧ x % q = c) (m + k)).card := by
  let W := 10^k
  have hw : 0 < W := by unfold W; positivity
  let good (p : ℕ) := (Finset.range W).filter (fun d => (W * p + d) % q ≠ c)
  let T := (levels (Prefixes a r) m).biUnion (fun p => (good p).image (fun d => W * p + d))
  let U := (Finset.range r).image a
  let B := levels (fun x => x ∈ Set.range a ∧ x % q = c) (m + k)
  have sub : levels (Set.range a) (m + k) ⊆ T ∪ U ∪ B := by
    intro x hx
    obtain ⟨hl, i, hi⟩ := at_level.mp hx
    by_cases hmod : x % q = c
    · exact Finset.mem_union_right _ (at_level.mpr ⟨hl, ⟨i, hi⟩, hmod⟩)
    apply Finset.mem_union_left
    by_cases early : i < r
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr early, hi⟩)
    apply Finset.mem_union_left
    have hq_lt : x / W < 10^m := (Nat.div_lt_iff_lt_mul hw).mpr
      (by unfold W; rw [← pow_add]; exact hl)
    have heq_x : W * (x / W) + x % W = x := by rw [Nat.add_comm, Nat.mod_add_div]
    refine Finset.mem_biUnion.mpr ⟨x / W, at_level.mpr ⟨hq_lt, prefix_of_div (by omega) hi⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨x % W,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x hw), by rwa [heq_x]⟩, heq_x⟩
  have hT : T.card ≤ (W - W / q) * (levels (Prefixes a r) m).card := by
    calc
      T.card ≤ ∑ p ∈ levels (Prefixes a r) m, ((good p).image (fun d => W * p + d)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ p ∈ levels (Prefixes a r) m, (good p).card :=
        Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ ≤ ∑ _p ∈ levels (Prefixes a r) m, (W - W / q) := by
        apply Finset.sum_le_sum
        intro p _
        have hpart := Finset.card_filter_add_card_filter_not (s := Finset.range W)
          (p := fun d => (W * p + d) % q = c)
        have hlo := (mod_fiber_card_bounds W p q c hq hc).1
        rw [Finset.card_range] at hpart
        have hgeq : good p = (Finset.range W).filter (fun d => ¬ (W * p + d) % q = c) := rfl
        rw [hgeq]; omega
      _ = (W - W / q) * (levels (Prefixes a r) m).card := by
        rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hU : U.card ≤ r := Finset.card_image_le.trans (Finset.card_range _).le
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add hT hU)) le_rfl))

/-- For any positive modulus `q`, a single residue class `c mod q` has at most
`10^k / q + 1` elements per earlier prefix of width `m` (plus the `r` seed terms). -/
theorem mod_single_class_bound (a : ℕ → ℕ) (r m k q c : ℕ) (hq : 0 < q) (hc : c < q) :
    (levels (fun x => x ∈ Set.range a ∧ x % q = c) (m + k)).card ≤
      (10^k / q + 1) * (levels (Prefixes a r) m).card + r := by
  let W := 10^k
  have hw : 0 < W := by unfold W; positivity
  let hit (p : ℕ) := (Finset.range W).filter (fun d => (W * p + d) % q = c)
  let T := (levels (Prefixes a r) m).biUnion (fun p => (hit p).image (fun d => W * p + d))
  let U := (Finset.range r).image a
  have sub : levels (fun x => x ∈ Set.range a ∧ x % q = c) (m + k) ⊆ T ∪ U := by
    intro x hx
    obtain ⟨hl, ⟨i, hi⟩, hmod⟩ := at_level.mp hx
    by_cases early : i < r
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr early, hi⟩)
    apply Finset.mem_union_left
    have hq_lt : x / W < 10^m := (Nat.div_lt_iff_lt_mul hw).mpr
      (by unfold W; rw [← pow_add]; exact hl)
    have heq_x : W * (x / W) + x % W = x := by rw [Nat.add_comm, Nat.mod_add_div]
    refine Finset.mem_biUnion.mpr ⟨x / W, at_level.mpr ⟨hq_lt, prefix_of_div (by omega) hi⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨x % W,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x hw), by rwa [heq_x]⟩, heq_x⟩
  have hT : T.card ≤ (W / q + 1) * (levels (Prefixes a r) m).card := by
    calc
      T.card ≤ ∑ p ∈ levels (Prefixes a r) m, ((hit p).image (fun d => W * p + d)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ p ∈ levels (Prefixes a r) m, (hit p).card :=
        Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ ≤ ∑ _p ∈ levels (Prefixes a r) m, (W / q + 1) :=
        Finset.sum_le_sum (fun p _ => (mod_fiber_card_bounds W p q c hq hc).2)
      _ = (W / q + 1) * (levels (Prefixes a r) m).card := by
        rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hU : U.card ≤ r := Finset.card_image_le.trans (Finset.card_range _).le
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hT hU))

/-- Full power-scale growth of a guarded stream forces EVERY residue class
`c mod q` (for any positive integer `q`) to have full power-scale growth. -/
theorem full_growth_mod_class {a : ℕ → ℕ} {r q c : ℕ} (cut : Guarded a r)
    (hfull : FullGrowth (Set.range a)) (hq : 0 < q) (hc : c < q) :
    FullGrowth (fun x => x ∈ Set.range a ∧ x % q = c) := by
  let G := fun x => x ∈ Set.range a ∧ x % q = c
  by_cases hq1 : q = 1
  · subst hq1
    have hc0 : c = 0 := by omega
    subst hc0
    have heqG : G = Set.range a := by
      ext x; simp only [G, Nat.mod_one, and_true]; rfl
    change FullGrowth G
    rw [heqG]; exact hfull
  by_contra hbad
  obtain ⟨M0, K0, hGexp⟩ := not_full_growth_exp_bound hbad
  let k := q
  have hk : 0 < k := hq
  let W := 10^k
  have hW : 10 ≤ W := by simpa [W] using Nat.pow_le_pow_right (by decide : 0 < 10) hk
  have hQ_pos : 1 ≤ W / q :=
    (Nat.le_div_iff_mul_le hq).mpr (by rw [one_mul]; exact (Nat.lt_pow_self (by decide : 1 < 10)).le)
  have hQ_le : W / q ≤ W := Nat.div_le_self W q
  let A := W - W / q
  have hgap : (1 * W + A * (W - 1)) + (W - 1) * (W / q) = 1 * W^2 := by
    have h1 : (A : ℤ) = (W : ℤ) - (W / q : ℕ) := Nat.cast_sub hQ_le
    have h2 : ((W - 1 : ℕ) : ℤ) = (W : ℤ) - 1 := by omega
    have hz : ((1 * W + A * (W - 1) + (W - 1) * (W / q) : ℕ) : ℤ) = ((1 * W^2 : ℕ) : ℤ) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
      rw [h1, h2]; ring
    exact_mod_cast hz
  let M := max M0 (k * 1 * W)
  have hmargin := margin_of_gap_slack (k := k) (w0 := 1) (v := 1) (A := A) (d := W / q) (M := M)
    hk le_rfl hQ_pos hgap (le_max_right _ _)
  have hM : 0 < M := lt_of_lt_of_le (by positivity : 0 < k * 1 * W) (le_max_right _ _)
  have hA_pos : 1 ≤ A := by
    have hq2 : W / q < W := Nat.div_lt_self (by omega) (by omega)
    omega
  have hwA : 1 ≤ 9 * A * k := by nlinarith
  let E := 9 * k * (r + 1) + r
  let qf := fun n => (levels (Prefixes a r) n).card + E
  have hrec (m : ℕ) (_ : 0 ≤ m) :
      1 * qf (m + 2 * k) ≤ 1 * qf (m + k) + 9 * A * (∑ j ∈ Finset.range k, qf (m + j)) +
        9 * (∑ j ∈ Finset.range k, (levels G (m + k + j)).card) := by
    have hs := prefix_steps cut (m + k) k
    have hsum : ∑ j ∈ Finset.range k, (levels (Set.range a) (m + k + j)).card ≤
        A * (∑ j ∈ Finset.range k, (levels (Prefixes a r) (m + j)).card) + k * r +
        ∑ j ∈ Finset.range k, (levels G (m + k + j)).card := by
      calc
        ∑ j ∈ Finset.range k, (levels (Set.range a) (m + k + j)).card
            ≤ ∑ j ∈ Finset.range k,
                (A * (levels (Prefixes a r) (m + j)).card + r + (levels G (m + k + j)).card) := by
              apply Finset.sum_le_sum
              intro j _
              rw [show m + k + j = (m + j) + k by omega]
              exact mod_residue_multiple_bound a r (m + j) k q c hq hc
        _ = A * (∑ j ∈ Finset.range k, (levels (Prefixes a r) (m + j)).card) + k * r +
              ∑ j ∈ Finset.range k, (levels G (m + k + j)).card := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
                Finset.card_range, smul_eq_mul]
    have hqsum : ∑ j ∈ Finset.range k, qf (m + j) =
        (∑ j ∈ Finset.range k, (levels (Prefixes a r) (m + j)).card) + k * E := by
      simp only [qf, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hE1 : 9 * k * (r + 1) ≤ E := Nat.le_add_right _ _
    have hE2 : E ≤ 9 * A * (k * E) := by
      calc
        E = 1 * E := (one_mul E).symm
        _ ≤ (9 * A * k) * E := Nat.mul_le_mul_right E hwA
        _ = 9 * A * (k * E) := by ring
    have h2 : 9 * ∑ j ∈ Finset.range k, (levels (Set.range a) (m + k + j)).card + 9 * k ≤
        9 * A * ∑ j ∈ Finset.range k, (levels (Prefixes a r) (m + j)).card + 9 * k * (r + 1) +
        9 * ∑ j ∈ Finset.range k, (levels G (m + k + j)).card := by
      have h9 := Nat.mul_le_mul_left 9 hsum
      calc
        9 * ∑ j ∈ Finset.range k, (levels (Set.range a) (m + k + j)).card + 9 * k
            ≤ 9 * (A * ∑ j ∈ Finset.range k, (levels (Prefixes a r) (m + j)).card + k * r +
                ∑ j ∈ Finset.range k, (levels G (m + k + j)).card) + 9 * k :=
              Nat.add_le_add_right h9 _
        _ = 9 * A * ∑ j ∈ Finset.range k, (levels (Prefixes a r) (m + j)).card + 9 * k * (r + 1) +
              9 * ∑ j ∈ Finset.range k, (levels G (m + k + j)).card := by ring
    dsimp only [qf]
    rw [one_mul, one_mul, hqsum, Nat.mul_add]
    rw [show m + 2 * k = (m + k) + k by omega]
    omega
  have hmono : Monotone qf := fun _ _ h => Nat.add_le_add_right (level_mono _ h) E
  have hqbound := weighted_exp_bound_inhom hmono hk (by decide : 0 < 1) hM hrec
    (hGexp M (le_max_left _ _)) hmargin
  let K := max (M^(0 + 2 * k) * qf (0 + 2 * k)) (9 * k * 10^(2 * k) * K0)
  have hE_pos : 0 < E := by unfold E; positivity
  have hK : 0 < K := lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos hM) (Nat.add_pos_right _ hE_pos))
    (le_max_left _ _)
  apply exp_bound_not_full_growth hM hK _ hfull
  intro n
  have hcov : (levels (Set.range a) n).card ≤ qf n := by
    have h1 := cover_terms a r n
    have h2 : r ≤ E := Nat.le_add_left _ _
    dsimp only [qf]; omega
  exact (Nat.mul_le_mul_left (M^n) hcov).trans (hqbound n)

/-- Every finite decimal word occurs as a contiguous block in a full-growth subset
of `Set.range a` whenever `Set.range a` has full growth. -/
theorem full_growth_word_class {a : ℕ → ℕ} (hfull : FullGrowth (Set.range a))
    {w : List ℕ} (hw : ∀ d ∈ w, d < 10) :
    FullGrowth (fun x => x ∈ Set.range a ∧ w <:+: (Nat.digits 10 x).reverse) := by
  let digits := fun x : ℕ => (Nat.digits 10 x).reverse
  obtain ⟨p, hp_pos, hp⟩ := render (w := w) (by decide : (1 : ℕ) ≠ 0) (by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | h
    · decide
    · exact hw t h)
  have hlen : 0 < (Nat.digits 10 p).length :=
    List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hp_pos.ne')
  let b := 10 ^ (Nat.digits 10 p).length
  have hb : 1 < b := Nat.one_lt_pow hlen.ne' (by decide)
  have havoid_not : ¬ FullGrowth (fun x => x ∈ Set.range a ∧ ¬ w <:+: digits x) := by
    intro hg
    obtain ⟨j, hj⟩ := hg b hb
    obtain ⟨S, hS, hs⟩ := OMA.R_oeis_a301743_R1_H2_R2.count_avoiding p j
    have hle := hj S (by
      rintro x hx ⟨_, hnw⟩
      apply hs x hx
      intro u v he
      apply hnw
      refine ⟨u ++ [1], v, ?_⟩
      change digits x = u ++ digits p ++ v at he
      have hdp : digits p = 1 :: w := hp
      rw [hdp] at he
      simpa [List.append_assoc] using he.symm)
    exact hle.not_ge hS
  have hdiff := full_growth_sdiff_of_not hfull havoid_not
  intro B hB
  obtain ⟨j, hj⟩ := hdiff B hB
  refine ⟨j, fun S hS => hj S ?_⟩
  rintro x hx ⟨hxa, hnnw⟩
  exact hS x hx ⟨hxa, not_not.mp (fun h => hnnw ⟨hxa, h⟩)⟩

-- `rare_mod_not_full_growth` and `dense_mod_not_full_growth` follow `full_growth_liminf_mod`.

/-- Full power-scale growth forces EVERY residue class `c mod q` (any `q ≥ 1`)
to exceed any rational proportion `u / v < 1 / q` at arbitrarily large decimal cutoffs. -/
theorem full_growth_limsup_mod {a : ℕ → ℕ} {r : ℕ} (cut : Guarded a r)
    (hfull : FullGrowth (Set.range a)) {q c u v : ℕ}
    (hq : 0 < q) (hc : c < q) (huv : u * q < v) (N : ℕ) :
    ∃ n ≥ N, u * (levels (Set.range a) n).card <
      v * (levels (fun x => x ∈ Set.range a ∧ x % q = c) n).card := by
  by_cases hq1 : q = 1
  · subst hq1
    have hc0 : c = 0 := by omega
    subst hc0
    obtain ⟨j, hj⟩ := hfull (2 * (N + 1)) (by omega)
    have hj_pos : 0 < j := by
      by_contra! hz; rw [show j = 0 by omega] at hj
      have := hj {0} (by intro x hx _; simp at hx; simp [hx]); simp at this
    have hle : (2 * (N + 1))^j ≤ 10^((2 * (N + 1)) * j) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_pow_self (by decide : 1 < 10)).le j
    have hpos : 0 < (levels (Set.range a) (max N ((2 * (N + 1)) * j))).card := by
      have h1 := hj (levels (Set.range a) ((2 * (N + 1)) * j))
        (fun x hx hf => at_level.mpr ⟨hx.trans_le hle, hf⟩)
      have h2 := level_mono (Set.range a) (le_max_right N ((2 * (N + 1)) * j))
      omega
    refine ⟨max N ((2 * (N + 1)) * j), le_max_left _ _, ?_⟩
    have heq : levels (fun x => x ∈ Set.range a ∧ x % 1 = 0) (max N ((2 * (N + 1)) * j)) =
        levels (Set.range a) (max N ((2 * (N + 1)) * j)) := by
      have hp : (fun x => x ∈ Set.range a ∧ x % 1 = 0) = Set.range a := by
        ext x; simp only [Nat.mod_one, and_true]; rfl
      rw [hp]
    rw [heq]
    exact Nat.mul_lt_mul_of_pos_right (by omega : u < v) hpos
  · by_contra! h
    have hbad : ¬ FullGrowth (Set.range a) := by
      let gap := v - u * q
      let k := q + v + 1
      have hk : 0 < k := by unfold k; omega
      let W := 10^k
      have hW : 10 ≤ W := by simpa [W] using Nat.pow_le_pow_right (by decide : 0 < 10) hk
      have hQ_gt : u * W < v * (W / q) := by
        have hdiv : W < (W / q + 1) * q := by
          have h1 := Nat.mod_add_div W q
          have h2 := Nat.mod_lt W hq
          have h3 : (W / q + 1) * q = q * (W / q) + q := by ring
          omega
        have hdiv_ge : v + 1 ≤ W / q := by
          apply (Nat.le_div_iff_mul_le hq).mpr
          have hv1 : v + 1 < 10^(v + 1) := Nat.lt_pow_self (by decide : 1 < 10)
          have hq1' : q < 10^q := Nat.lt_pow_self (by decide : 1 < 10)
          have := Nat.mul_lt_mul_of_lt_of_le hv1 hq1'.le (by positivity)
          rw [← pow_add] at this
          exact (this.trans_le (Nat.pow_le_pow_right (by decide : 0 < 10) (by unfold k; omega))).le
        nlinarith
      have huv_lt : u < v := by
        have : u * 1 ≤ u * q := Nat.mul_le_mul_left u hq; omega
      let g := v - u
      have hg_pos : 0 < g := by unfold g; omega
      let A := v * (W - W / q)
      let d := v * (W / q) - u * W
      have hd_pos : 1 ≤ d := by unfold d; omega
      have hQ_le : W / q ≤ W := Nat.div_le_self W q
      have hgap : (g * W + A * (W - 1)) + (W - 1) * d = g * W^2 := by
        have h1 : (g : ℤ) = (v : ℤ) - u := by omega
        have h2 : (d : ℤ) = (v : ℤ) * (W / q : ℕ) - (u : ℤ) * W := by omega
        have h3 : (A : ℤ) = (v : ℤ) * ((W : ℤ) - (W / q : ℕ)) := by
          dsimp only [A]; push_cast [Nat.cast_sub hQ_le]; ring
        have h4 : ((W - 1 : ℕ) : ℤ) = (W : ℤ) - 1 := by omega
        have hz : ((g * W + A * (W - 1) + (W - 1) * d : ℕ) : ℤ) = ((g * W^2 : ℕ) : ℤ) := by
          push_cast; rw [h1, h2, h3, h4]; ring
        exact_mod_cast hz
      have hmargin := margin_of_gap (k := k) (w0 := g) (v := v) (A := A) (d := d)
        hk (Nat.sub_le v u) hd_pos hgap
      have hWsub_pos : 1 ≤ W - W / q := by
        have : W / q < W := Nat.div_lt_self (by omega) (by omega); omega
      have hwA : g ≤ 9 * A * k := by
        have h1 : g ≤ v := Nat.sub_le v u
        have h2 : v ≤ A := Nat.le_mul_of_pos_right v hWsub_pos
        nlinarith
      have hlevel (m : ℕ) (hm : N ≤ m) :
          g * (levels (Set.range a) (m + k)).card ≤ A * (levels (Prefixes a r) m).card + v * r := by
        have h1 := Nat.mul_le_mul_left v (mod_residue_multiple_bound a r m k q c hq hc)
        have h2 : v * (levels (fun x => x ∈ Set.range a ∧ x % q = c) (m + k)).card ≤
            u * (levels (Set.range a) (m + k)).card := h (m + k) (by omega)
        have h3 : g * (levels (Set.range a) (m + k)).card + u * (levels (Set.range a) (m + k)).card =
            v * (levels (Set.range a) (m + k)).card := by
          rw [← Nat.add_mul, show g + u = v by unfold g; omega]
        have h4 : v * ((W - W / q) * (levels (Prefixes a r) m).card + r +
            (levels (fun x => x ∈ Set.range a ∧ x % q = c) (m + k)).card) =
            A * (levels (Prefixes a r) m).card + v * r +
            v * (levels (fun x => x ∈ Set.range a ∧ x % q = c) (m + k)).card := by
          unfold A; ring
        change v * (levels (Set.range a) (m + k)).card ≤
          v * ((W - W / q) * (levels (Prefixes a r) m).card + r +
            (levels (fun x => x ∈ Set.range a ∧ x % q = c) (m + k)).card) at h1
        rw [h4] at h1
        omega
      have hrec := rec_from_level_bound cut hk hg_pos hwA hlevel
      let E := 9 * k * (v * r + g) + r
      let qf := fun n => (levels (Prefixes a r) n).card + E
      let M := k * v * W
      have hM : 0 < M := Nat.mul_pos (Nat.mul_pos hk (by omega)) (by omega)
      have hmono : Monotone qf := fun _ _ h => Nat.add_le_add_right (level_mono _ h) E
      have hqbound := weighted_exp_bound hmono hk hg_pos hM hrec hmargin
      let K := M^(N + 2 * k) * qf (N + 2 * k)
      have hE_pos : 0 < E := by
        have : 0 < 9 * k * (v * r + g) := Nat.mul_pos (by omega) (by omega)
        unfold E; omega
      have hK : 0 < K := Nat.mul_pos (Nat.pow_pos hM) (Nat.add_pos_right _ hE_pos)
      apply exp_bound_not_full_growth hM hK
      intro n
      have hcov : (levels (Set.range a) n).card ≤ qf n := by
        have h1 := cover_terms a r n
        have h2 : r ≤ E := Nat.le_add_left _ _
        dsimp only [qf]; omega
      exact (Nat.mul_le_mul_left (M^n) hcov).trans (hqbound n)
    exact hbad hfull

-- `rare_mod_not_full_growth` and `dense_mod_not_full_growth` are proved directly
-- from `full_growth_limsup_mod` and `full_growth_liminf_mod` below.

/-- Full power-scale growth forces EVERY residue class `c mod q` (any `q ≥ 1`)
to fall below any rational proportion `u / v > 1 / q` at arbitrarily large decimal cutoffs. -/
theorem full_growth_liminf_mod {a : ℕ → ℕ} {r : ℕ} (cut : Guarded a r)
    (hfull : FullGrowth (Set.range a)) {q c u v : ℕ}
    (hq : 0 < q) (hc : c < q) (hvu : v < u * q) (N : ℕ) :
    ∃ n ≥ N, v * (levels (fun x => x ∈ Set.range a ∧ x % q = c) n).card <
      u * (levels (Set.range a) n).card := by
  by_cases hv0 : v = 0
  · subst hv0
    obtain ⟨j, hj⟩ := hfull (2 * (N + 1)) (by omega)
    have hj_pos : 0 < j := by
      by_contra! hz; rw [show j = 0 by omega] at hj
      have := hj {0} (by intro x hx _; simp at hx; simp [hx]); simp at this
    have hle : (2 * (N + 1))^j ≤ 10^((2 * (N + 1)) * j) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_pow_self (by decide : 1 < 10)).le j
    have hpos : 0 < (levels (Set.range a) (max N ((2 * (N + 1)) * j))).card := by
      have h1 := hj (levels (Set.range a) ((2 * (N + 1)) * j))
        (fun x hx hf => at_level.mpr ⟨hx.trans_le hle, hf⟩)
      have h2 := level_mono (Set.range a) (le_max_right N ((2 * (N + 1)) * j))
      omega
    have hu_pos : 0 < u := by
      by_contra! hz; rw [show u = 0 by omega, Nat.zero_mul] at hvu; omega
    exact ⟨max N ((2 * (N + 1)) * j), le_max_left _ _, by simpa using Nat.mul_pos hu_pos hpos⟩
  · by_contra! h
    have hv_pos : 0 < v := Nat.pos_of_ne_zero hv0
    by_cases huv : v < u
    · let b := 2 * (N + 1)
      obtain ⟨t, ht⟩ := hfull b (by unfold b; omega)
      have ht_pos : 0 < t := by
        by_contra! hz; rw [show t = 0 by omega] at ht
        have := ht {0} (by intro x hx _; simp at hx; simp [hx]); simp at this
      have hle_pow : b^t ≤ 10^(b * t) := by
        rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_pow_self (by decide : 1 < 10)).le t
      have hpos : 0 < (levels (Set.range a) (max N (b * t))).card := by
        have h1 := ht (levels (Set.range a) (b * t))
          (fun x hx hf => at_level.mpr ⟨hx.trans_le hle_pow, hf⟩)
        have h2 := level_mono (Set.range a) (le_max_right N (b * t))
        omega
      have hsub : (levels (fun x => x ∈ Set.range a ∧ x % q = c) (max N (b * t))).card ≤
          (levels (Set.range a) (max N (b * t))).card := by
        apply Finset.card_le_card; intro x hx
        obtain ⟨hl, hm, _⟩ := at_level.mp hx; exact at_level.mpr ⟨hl, hm⟩
      have hd := h (max N (b * t)) (le_max_left _ _)
      have := Nat.mul_le_mul_left v hsub
      nlinarith
    · have hu_pos : 0 < u := by
        by_contra! hz; rw [show u = 0 by omega, Nat.zero_mul] at hvu; omega
      let k := v + q + 1
      have hk : 0 < k := by unfold k; omega
      let W := 10^k
      have hW : 10 ≤ W := by simpa [W] using Nat.pow_le_pow_right (by decide : 0 < 10) hk
      let A := v * (W / q + 1)
      have hAW : A < u * W := by
        have hq_mul : q * (W / q) ≤ W := by
          rw [Nat.mul_comm]; exact Nat.div_mul_le_self W q
        have hv_lt : v * q < W := by
          have h1 := Nat.mul_lt_mul_of_lt_of_le
            (Nat.lt_pow_self (by decide : 1 < 10) (n := v))
            (Nat.lt_pow_self (by decide : 1 < 10) (n := q)).le (by positivity)
          rw [← pow_add] at h1
          exact h1.trans_le (Nat.pow_le_pow_right (by decide : 0 < 10) (by unfold k; omega))
        apply Nat.lt_of_mul_lt_mul_left (a := q)
        calc
          q * A = v * (q * (W / q)) + v * q := by unfold A; ring
          _ ≤ v * W + v * q := Nat.add_le_add_right (Nat.mul_le_mul_left v hq_mul) _
          _ < v * W + W := Nat.add_lt_add_left hv_lt _
          _ = (v + 1) * W := by ring
          _ ≤ (u * q) * W := Nat.mul_le_mul_right W hvu
          _ = q * (u * W) := by ring
      let d := u * W - A
      have hd_pos : 1 ≤ d := by unfold d; omega
      have hgap : (u * W + A * (W - 1)) + (W - 1) * d = u * W^2 := by
        have h1 : (d : ℤ) = (u : ℤ) * W - A := by omega
        have h2 : ((W - 1 : ℕ) : ℤ) = (W : ℤ) - 1 := by omega
        have hz : ((u * W + A * (W - 1) + (W - 1) * d : ℕ) : ℤ) = ((u * W^2 : ℕ) : ℤ) := by
          push_cast; rw [h1, h2]; ring
        exact_mod_cast hz
      have hmargin := margin_of_gap (k := k) (w0 := u) (v := u) (A := A) (d := d)
        hk le_rfl hd_pos hgap
      have hwA : u ≤ 9 * A * k := by
        have huv_le : u ≤ v := Nat.le_of_not_lt huv
        have hA_ge_v : v ≤ A := Nat.le_mul_of_pos_right v (Nat.succ_pos _)
        have h1 : u ≤ A := huv_le.trans hA_ge_v
        nlinarith
      have hlevel (m : ℕ) (hm : N ≤ m) :
          u * (levels (Set.range a) (m + k)).card ≤ A * (levels (Prefixes a r) m).card + v * r := by
        have h1 := h (m + k) (by omega)
        have h2 := Nat.mul_le_mul_left v (mod_single_class_bound a r m k q c hq hc)
        rw [Nat.mul_add] at h2
        exact h1.trans (by simpa only [A, Nat.mul_assoc] using h2)
      have hrec := rec_from_level_bound cut hk hu_pos hwA hlevel
      let E := 9 * k * (v * r + u) + r
      let qf := fun n => (levels (Prefixes a r) n).card + E
      let M := k * u * W
      have hM : 0 < M := by unfold M; positivity
      have hmono : Monotone qf := fun _ _ h => Nat.add_le_add_right (level_mono _ h) E
      have hqbound := weighted_exp_bound hmono hk hu_pos hM hrec hmargin
      let K := M^(N + 2 * k) * qf (N + 2 * k)
      have hE_pos : 0 < E := by unfold E; positivity
      have hK : 0 < K := Nat.mul_pos (Nat.pow_pos hM) (Nat.add_pos_right _ hE_pos)
      exact exp_bound_not_full_growth hM hK (fun n =>
        (Nat.mul_le_mul_left (M^n) (by
          have h1 := cover_terms a r n
          have h2 : r ≤ E := Nat.le_add_left _ _
          dsimp only [qf]; omega)).trans (hqbound n)) hfull

/-- If residue class `c mod q` stays at density `≤ u / v < 1 / q` from cutoff `N` onward,
then `¬ FullGrowth (Set.range a)`. -/
theorem rare_mod_not_full_growth {a : ℕ → ℕ} {r q c u v N : ℕ} (cut : Guarded a r)
    (hq : 0 < q) (hc : c < q) (huv : u * q < v)
    (rare : ∀ n ≥ N,
      v * (levels (fun x => x ∈ Set.range a ∧ x % q = c) n).card ≤
      u * (levels (Set.range a) n).card) :
    ¬ FullGrowth (Set.range a) := by
  intro hfull
  obtain ⟨n, hn, hlt⟩ := full_growth_limsup_mod cut hfull hq hc huv N
  exact hlt.not_ge (rare n hn)

/-- If residue class `c mod q` stays at density `≥ u / v > 1 / q` from cutoff `N` onward,
then `¬ FullGrowth (Set.range a)`. -/
theorem dense_mod_not_full_growth {a : ℕ → ℕ} {r q c u v N : ℕ} (cut : Guarded a r)
    (hq : 0 < q) (hc : c < q) (hvu : v < u * q)
    (dense : ∀ n ≥ N,
      u * (levels (Set.range a) n).card ≤
      v * (levels (fun x => x ∈ Set.range a ∧ x % q = c) n).card) :
    ¬ FullGrowth (Set.range a) := by
  intro hfull
  obtain ⟨n, hn, hlt⟩ := full_growth_liminf_mod cut hfull hq hc hvu N
  exact hlt.not_ge (dense n hn)

/-- Under FullGrowth (Set.range a), for every `t : ℕ`, the set of terms with
exact trailing-zero valuation `t` (`10^t ∣ x ∧ ¬ 10^(t+1) ∣ x`) has FullGrowth. -/
theorem full_growth_exact_trailing_zeros {a : ℕ → ℕ} {r : ℕ} (cut : Guarded a r)
    (hfull : FullGrowth (Set.range a)) (t : ℕ) :
    FullGrowth (fun x => x ∈ Set.range a ∧ 10^t ∣ x ∧ ¬ 10^(t + 1) ∣ x) := by
  have hsub := full_growth_mod_class cut hfull (q := 10^(t + 1)) (c := 10^t)
    (by positivity) (Nat.pow_lt_pow_right (by decide : 1 < 10) (Nat.lt_succ_self t))
  intro b hb
  obtain ⟨j, hj⟩ := hsub b hb
  refine ⟨j, fun S hS => hj S ?_⟩
  rintro x hx ⟨hxa, hmod⟩
  refine hS x hx ⟨hxa, ?_, ?_⟩
  · have h1 := Nat.dvd_of_mod_eq_zero (by
      rw [← Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 10 (Nat.le_succ t)), hmod, Nat.mod_self])
    exact h1
  · intro hdiv
    have h0 : x % 10^(t + 1) = 0 := Nat.mod_eq_zero_of_dvd hdiv
    have hpos : 0 < 10^t := by positivity
    omega

/-- Full power-scale growth of `Set.range a` implies the late near-maximal growth
window hypothesis `H1` of Window.lean (PR 400065). -/
theorem full_growth_to_window_h1 {a : ℕ → ℕ} (_ha : IsLexEarliest a)
    (hfull : FullGrowth (Set.range a)) :
    let P := fun x : ℕ => ∃ i ≥ 12, (Nat.digits 10 x).reverse <+: (Nat.digits 10 (a i)).reverse
    let A := fun t : ℕ => (Finset.range (10^t)).filter P
    ∀ k : ℕ, 0 < k → ∀ N, ∃ n ≥ N,
      2 * (10^k * (A n).card) < 2 * (A (n + k)).card + (A n).card := by
  intro P A k hk N
  by_contra! h
  let M := 2 * k * 10^k
  have hM : 0 < M := by unfold M; positivity
  have hratio : (2 * 10^k - 1) * M^k ≤ 2 * (10 * M - 1)^k := by
    have hbl := binom_lower (10 * M) k (by positivity)
    have h1 := Nat.mul_le_mul_left 2 hbl
    have hpow : (10 * M)^k = 10^k * M^k := mul_pow 10 M k
    have hterm : 2 * k * (10 * M)^(k - 1) ≤ M^k := by
      calc
        2 * k * (10 * M)^(k - 1) = (2 * k * 10^(k - 1)) * M^(k - 1) := by
          rw [mul_pow]; ring
        _ ≤ M * M^(k - 1) := Nat.mul_le_mul_right _ (by
          have : 10^(k - 1) ≤ 10^k := Nat.pow_le_pow_right (by decide) (Nat.sub_le k 1)
          unfold M; nlinarith)
        _ = M^k := by rw [← pow_succ', show k - 1 + 1 = k by omega]
    have h10k : 1 ≤ 10^k := Nat.one_le_pow _ _ (by decide)
    have heq : (2 * 10^k - 1) * M^k + M^k = 2 * (10 * M)^k := by
      rw [hpow]; have : (2 * 10^k - 1) + 1 = 2 * 10^k := by omega
      calc
        (2 * 10^k - 1) * M^k + M^k = ((2 * 10^k - 1) + 1) * M^k := by ring
        _ = 2 * (10^k * M^k) := by rw [this]; ring
    have heq2 : 2 * (k * (10 * M)^(k - 1)) = 2 * k * (10 * M)^(k - 1) := by ring
    rw [Nat.mul_add, heq2] at h1
    omega
  have hmono_A : Monotone (fun t => (A t).card) := fun _ _ hle => level_mono P hle
  let q := fun t => (A t).card + 12
  have hmono_q : Monotone q := fun _ _ hle => Nat.add_le_add_right (hmono_A hle) 12
  let P0 := 10 * M - 1
  have hP0 : 0 < P0 := by unfold P0; omega
  have hstep (n : ℕ) (hn : N ≤ n) : 2 * q (n + k) ≤ (2 * 10^k - 1) * q n := by
    have hn' : 2 * (A (n + k)).card + (A n).card ≤ 2 * (10^k * (A n).card) := h n hn
    have h10k : 1 ≤ 10^k := Nat.one_le_pow _ _ (by decide)
    have hA : 2 * (A (n + k)).card ≤ (2 * 10^k - 1) * (A n).card := by
      have : (2 * 10^k - 1) * (A n).card + (A n).card = 2 * (10^k * (A n).card) := by
        calc
          (2 * 10^k - 1) * (A n).card + (A n).card = ((2 * 10^k - 1) + 1) * (A n).card := by ring
          _ = 2 * (10^k * (A n).card) := by rw [show (2 * 10^k - 1) + 1 = 2 * 10^k by omega]; ring
      omega
    have h12 : 2 * 12 ≤ (2 * 10^k - 1) * 12 := Nat.mul_le_mul_right 12 (by
      have : 10 ≤ 10^k := by simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hk
      omega)
    dsimp only [q]; rw [Nat.mul_add, Nat.mul_add]; omega
  let K := M^(N + k) * q (N + k)
  have hK : 0 < K := Nat.mul_pos (Nat.pow_pos hM) (by dsimp only [q]; omega)
  have hbound (n : ℕ) : M^n * q n ≤ K * P0^n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hlt : n < N + k
      · calc
          M^n * q n ≤ M^(N + k) * q (N + k) :=
            Nat.mul_le_mul (Nat.pow_le_pow_right hM hlt.le) (hmono_q hlt.le)
          _ = K * 1 := by simp [K]
          _ ≤ K * P0^n := Nat.mul_le_mul_left K (Nat.one_le_pow _ _ hP0)
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ n by omega)
        rw [Nat.add_comm]
        apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
        calc
          2 * (M^(m + k) * q (m + k)) = M^k * (M^m * (2 * q (m + k))) := by rw [pow_add]; ring
          _ ≤ M^k * (M^m * ((2 * 10^k - 1) * q m)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hstep m (by omega)))
          _ = ((2 * 10^k - 1) * M^k) * (M^m * q m) := by ring
          _ ≤ (2 * P0^k) * (K * P0^m) := Nat.mul_le_mul hratio (ih m (by omega))
          _ = 2 * (K * P0^(m + k)) := by rw [pow_add]; ring
  apply exp_bound_not_full_growth hM hK _ hfull
  intro n
  have hcov : (levels (Set.range a) n).card ≤ q n := by
    have sub : levels (Set.range a) n ⊆ A n ∪ (Finset.range 12).image a := by
      intro x hx
      obtain ⟨hl, i, hi⟩ := at_level.mp hx
      by_cases h12 : i < 12
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr h12, hi⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hl, i, by omega, ⟨[], by simp [hi]⟩⟩)
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add le_rfl (Finset.card_image_le.trans (Finset.card_range _).le)))
  exact (Nat.mul_le_mul_left (M^n) hcov).trans (hbound n)

/-- Combining `full_growth_to_window_h1` with Window.lean (`R1.H2.R1.H2.R1`):
full power-scale growth plus vanishing one-digit-shift failure density forces
every positive integer to occur in A301743. -/
theorem greedy_full_growth_sparse_hits {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (hfull : FullGrowth (Set.range a))
    (hsparse :
      let P := fun x : ℕ => ∃ i ≥ 12, (Nat.digits 10 x).reverse <+: (Nat.digits 10 (a i)).reverse
      let A := fun t : ℕ => (Finset.range (10^t)).filter P
      let B := fun t => (A t).filter (fun y => ∃ d, y < 10^(d + 1) ∧ ¬ P (y % 10^d))
      ∀ L : ℕ, ∃ N, ∀ n ≥ N, L * (B n).card ≤ (A n).card) :
    ∀ m : ℕ, 0 < m → ∃ i, a i = m := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  intro m hm
  by_contra miss
  let P := fun x : ℕ => ∃ i ≥ 12, (Nat.digits 10 x).reverse <+: (Nat.digits 10 (a i)).reverse
  let p := 1 + 10 * m
  let k := (Nat.digits 10 p).length
  have hpos : 0 < p := by unfold p; omega
  have hk : 0 < k := List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hpos.ne')
  have hp : p < 10^k := (Nat.digits_length_le_iff (by decide : 1 < 10) p).mp le_rfl
  obtain ⟨n, _, x, ⟨i, hi, w, hw⟩, hx⟩ :=
    OMA.R_oeis_a301743_R1_H2_R1_H2_R1.leading_block P
      (full_growth_to_window_h1 ha hfull) hsparse k p hk hp 0
  have hl : (Nat.digits 10 (x % 10^n)).length ≤ n :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr (Nat.mod_lt _ (by positivity))
  have hs := Nat.digits_append_zeroes_append_digits (b := 10)
    (k := n - (Nat.digits 10 (x % 10^n)).length) (n := x % 10^n) (by decide) hpos
  rw [Nat.add_sub_of_le hl, ← hx, Nat.mod_add_div] at hs
  have hpm : Nat.digits 10 (x / 10^n) = 1 :: Nat.digits 10 m := by
    rw [hx]
    exact Nat.digits_add 10 (by decide) 1 m (by decide) (Or.inl (by decide))
  rw [hpm] at hs
  rw [← hs, List.reverse_append, List.reverse_cons, List.append_assoc, List.append_assoc] at hw
  obtain ⟨j, _, hj⟩ := OMA.R_oeis_a301743_R1_H2_R1_H2_R1.guarded_cut ha hv hi
    (m := m) (by omega) (d := 1) (by decide) hw.symm
  exact miss ⟨j, hj⟩

end Sum301.ModDensity
