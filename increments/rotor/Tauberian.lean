import RelaxedCap
import CapacityCurvature

/-!
# Discrete Tauberian energy-discrepancy identities, sharp Cesàro bounds,
# non-divergence of discrepancy, and exact capacity-excess Pythagorean law for A402155

Define the monotone Legendre price `price n : ℤ := (c n 0 : ℤ) - RotorDual.posMark (a (n + 1))`
and the real energy deficit `deficit n : ℝ := (n : ℝ) ^ 2 * q 0 - ((RotorDual.E n - (n : ℤ) : ℤ) : ℝ)`.

We prove:
1. `price_sum_exact`: for all `N L : ℕ`,
       `2 * ∑ j ∈ Ico N (N + L), ((price j : ℝ) - (j : ℝ) * q 0) = deficit N - deficit (N + L) + L * q 0`.
2. `price_tauberian_upper` & `price_tauberian_lower`: by monotonicity of `price` (`RotorDual.monotone_price`),
   for all `N : ℕ` and `1 ≤ L`,
       `price N - N * q 0 ≤ L * q 0 / 2 + (deficit N - deficit (N + L)) / (2 * L)`,
   and for `1 ≤ L ≤ N`,
       `-L * q 0 / 2 + (deficit (N - L) - deficit N) / (2 * L) ≤ price N - N * q 0`.
3. `deficit_linear_osc_implies_bounded`: if `∃ α A, ∀ n, |deficit n - α * n| ≤ A`, then
   `|c(n, 0) - n * q(0)| = O(1)` (and more generally `deficit_step_iff_bounded`: bounded discrepancy
   at zero is **exact equivalent** to bounded single-step increments `|deficit (n + 1) - deficit n| ≤ B`).
4. `cesaro_price_sharp`: sharp two-sided Cesàro bound for every `N ≥ 1`:
       `-200 + q 0 / 2 ≤ (∑ j ∈ range N, ((price j : ℝ) - j * q 0)) / N ≤ q 0 / 2 - 1 / (2 * 10^11)`.
5. `discrepancy_frequently_bounded`, `discrepancy_not_tendsto_top`, `discrepancy_not_tendsto_bot`:
   on every `[N, 1001 * N)` there exists `j` with `c j 0 - j * q 0 ≤ 2`, and on every `[N, 2 * N)`
   there exists `j` with `c j 0 - j * q 0 ≥ -400`; hence `c n 0 - n * q 0` cannot tend to `+∞` or `-∞`.
6. `jumpTime_legendre_exact` & `capacity_excess_identity`: at the exact jump time
   `n_k = (jumpTime k).toNat`, `2 * n_k * k - Phi k = E n_k - n_k`, yielding the exact identity
       `((Phi k : ℝ) - k^2 / q 0) + q 0 * (n_k - k / q 0)^2 = deficit n_k`.
7. `capacity_excess_theta`: exact two-sided linear scaling `c₁ * k ≤ Phi k - k^2 / q 0 ≤ C₁ * k`
   for all `k ≥ 1` on the pure discrete-geometry integer capacity `Phi`.
-/

noncomputable section
namespace RotorLog
open Finset Real OMA.S_oeis_a402155

/-- Monotone discrete Legendre price `c(n, 0) - [a(n + 1) > 0]`. -/
def price (n : ℕ) : ℤ := (c n 0 : ℤ) - RotorDual.posMark (a (n + 1))

/-- Real-valued energy deficit `n^2 * q(0) - (E_n - n)`. -/
def deficit (n : ℕ) : ℝ :=
  (n : ℝ) ^ 2 * q 0 - ((RotorDual.E n - (n : ℤ) : ℤ) : ℝ)

lemma deficit_zero : deficit 0 = 0 := by
  unfold deficit
  have hE0 : RotorDual.E 0 = 0 := by
    have h := RotorDual.integral 0
    simp at h; omega
  simp [hE0]

lemma price_mono : Monotone price := RotorDual.monotone_price

lemma price_close_c (n : ℕ) :
    (price n : ℤ) ≤ (c n 0 : ℤ) ∧ (c n 0 : ℤ) ≤ (price n : ℤ) + 1 := by
  unfold price RotorDual.posMark
  split_ifs <;> omega

lemma E_sub_eq_two_sum_price (N : ℕ) :
    RotorDual.E N - (N : ℤ) = 2 * ∑ j ∈ range N, price j := by
  have h := RotorDual.integral N
  have hsplit : ∑ j ∈ range N, price j =
      ∑ j ∈ range N, (c j 0 : ℤ) - ∑ j ∈ range N, RotorDual.posMark (a (j + 1)) := by
    unfold price; rw [Finset.sum_sub_distrib]
  omega

/-- Exact block-sum identity connecting `price j - j * q 0` to `deficit N - deficit (N + L)`. -/
theorem price_sum_exact (N L : ℕ) :
    2 * ∑ j ∈ Ico N (N + L), ((price j : ℝ) - (j : ℝ) * q 0) =
      deficit N - deficit (N + L) + (L : ℝ) * q 0 := by
  have hsum_Ico : ∀ f : ℕ → ℝ, ∑ j ∈ Ico N (N + L), f j =
      ∑ j ∈ range (N + L), f j - ∑ j ∈ range N, f j := by
    intro f
    have h := Finset.sum_range_add_sum_Ico f (Nat.le_add_right N L)
    linarith
  have hprice_R : ∀ M : ℕ, 2 * ∑ j ∈ range M, (price j : ℝ) =
      ((RotorDual.E M - (M : ℤ) : ℤ) : ℝ) := by
    intro M
    have hZ := E_sub_eq_two_sum_price M
    have hR : ((2 * ∑ j ∈ range M, price j : ℤ) : ℝ) = ((RotorDual.E M - (M : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hZ.symm
    simpa [Int.cast_sum] using hR
  have hsum_j : ∀ M : ℕ, 2 * ∑ j ∈ range M, (j : ℝ) = (M : ℝ) ^ 2 - (M : ℝ) := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast; ring
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mul_sub, hsum_Ico (fun j => (price j : ℝ)),
      hsum_Ico (fun j => (j : ℝ)), mul_sub, hprice_R (N + L), hprice_R N]
  have hj : 2 * ((∑ j ∈ range (N + L), (j : ℝ) - ∑ j ∈ range N, (j : ℝ)) * q 0) =
      (((N + L : ℕ) : ℝ) ^ 2 - ((N + L : ℕ) : ℝ) - ((N : ℝ) ^ 2 - (N : ℝ))) * q 0 := by
    have h1 := hsum_j (N + L)
    have h2 := hsum_j N
    have hdiff : 2 * (∑ j ∈ range (N + L), (j : ℝ) - ∑ j ∈ range N, (j : ℝ)) =
        ((N + L : ℕ) : ℝ) ^ 2 - ((N + L : ℕ) : ℝ) - ((N : ℝ) ^ 2 - (N : ℝ)) := by linarith
    rw [← mul_assoc, hdiff]
  rw [hj]
  unfold deficit
  push_cast
  ring

/-- **Forward discrete Tauberian upper bound** on `price N - N * q 0` for any window `L ≥ 1`. -/
theorem price_tauberian_upper (N : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    (price N : ℝ) - (N : ℝ) * q 0 ≤
      (L : ℝ) * q 0 / 2 + (deficit N - deficit (N + L)) / (2 * (L : ℝ)) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hmono : ∑ _j ∈ Ico N (N + L), (price N : ℝ) ≤ ∑ j ∈ Ico N (N + L), (price j : ℝ) := by
    apply Finset.sum_le_sum
    intro j hj
    exact_mod_cast price_mono (Finset.mem_Ico.mp hj).1
  have hconst : ∑ _j ∈ Ico N (N + L), (price N : ℝ) = (L : ℝ) * (price N : ℝ) := by
    simp [Nat.card_Ico]
  have hsum_j : 2 * ∑ j ∈ Ico N (N + L), (j : ℝ) =
      2 * (N : ℝ) * (L : ℝ) + (L : ℝ) ^ 2 - (L : ℝ) := by
    have h1 : ∀ M : ℕ, 2 * ∑ j ∈ range M, (j : ℝ) = (M : ℝ) ^ 2 - (M : ℝ) := by
      intro M; induction M with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
    have hsplit := Finset.sum_range_add_sum_Ico (fun j : ℕ => (j : ℝ)) (Nat.le_add_right N L)
    have hA := h1 (N + L)
    have hB := h1 N
    push_cast at hA
    linarith
  have hex := price_sum_exact N L
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mul_sub] at hex
  have hineq : 2 * (L : ℝ) * ((price N : ℝ) - (N : ℝ) * q 0) - (L : ℝ) ^ 2 * q 0 ≤
      deficit N - deficit (N + L) := by
    have h2 : 2 * (L : ℝ) * (price N : ℝ) ≤ 2 * ∑ j ∈ Ico N (N + L), (price j : ℝ) := by linarith
    have h3 : 2 * ((∑ j ∈ Ico N (N + L), (j : ℝ)) * q 0) =
        (2 * (N : ℝ) * (L : ℝ) + (L : ℝ) ^ 2 - (L : ℝ)) * q 0 := by
      rw [← mul_assoc, hsum_j]
    linarith
  have hdiv : ((price N : ℝ) - (N : ℝ) * q 0) - (L : ℝ) * q 0 / 2 ≤
      (deficit N - deficit (N + L)) / (2 * (L : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  linarith

/-- **Backward discrete Tauberian lower bound** on `price N - N * q 0` for any `1 ≤ L ≤ N`. -/
theorem price_tauberian_lower {N L : ℕ} (hL : 1 ≤ L) (hLN : L ≤ N) :
    -(L : ℝ) * q 0 / 2 + (deficit (N - L) - deficit N) / (2 * (L : ℝ)) ≤
      (price N : ℝ) - (N : ℝ) * q 0 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hadd : N - L + L = N := Nat.sub_add_cancel hLN
  have hmono : ∑ j ∈ Ico (N - L) N, (price j : ℝ) ≤ ∑ _j ∈ Ico (N - L) N, (price N : ℝ) := by
    apply Finset.sum_le_sum
    intro j hj
    exact_mod_cast price_mono (Finset.mem_Ico.mp hj).2.le
  have hconst : ∑ _j ∈ Ico (N - L) N, (price N : ℝ) = (L : ℝ) * (price N : ℝ) := by
    rw [Finset.sum_const, Nat.card_Ico, Nat.sub_sub_self hLN, nsmul_eq_mul]
  have hsum_j : 2 * ∑ j ∈ Ico (N - L) N, (j : ℝ) =
      2 * (N : ℝ) * (L : ℝ) - (L : ℝ) ^ 2 - (L : ℝ) := by
    have h1 : ∀ M : ℕ, 2 * ∑ j ∈ range M, (j : ℝ) = (M : ℝ) ^ 2 - (M : ℝ) := by
      intro M; induction M with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
    have hsplit := Finset.sum_range_add_sum_Ico (fun j : ℕ => (j : ℝ)) (Nat.sub_le N L)
    have hA := h1 N
    have hB := h1 (N - L)
    have hsubR : ((N - L : ℕ) : ℝ) = (N : ℝ) - (L : ℝ) := Nat.cast_sub hLN
    rw [hsubR] at hB
    linarith
  have hex := price_sum_exact (N - L) L
  rw [hadd, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_sub] at hex
  have hineq : deficit (N - L) - deficit N ≤
      2 * (L : ℝ) * ((price N : ℝ) - (N : ℝ) * q 0) + (L : ℝ) ^ 2 * q 0 := by
    have h2 : 2 * ∑ j ∈ Ico (N - L) N, (price j : ℝ) ≤ 2 * (L : ℝ) * (price N : ℝ) := by linarith
    have h3 : 2 * ((∑ j ∈ Ico (N - L) N, (j : ℝ)) * q 0) =
        (2 * (N : ℝ) * (L : ℝ) - (L : ℝ) ^ 2 - (L : ℝ)) * q 0 := by
      rw [← mul_assoc, hsum_j]
    linarith
  have hdiv : (deficit (N - L) - deficit N) / (2 * (L : ℝ)) ≤
      ((price N : ℝ) - (N : ℝ) * q 0) + (L : ℝ) * q 0 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

/-- Exact single-step identity for `deficit (n + 1) - deficit n`. -/
theorem deficit_step_exact (n : ℕ) :
    deficit (n + 1) - deficit n = q 0 - 2 * ((price n : ℝ) - (n : ℝ) * q 0) := by
  have h := price_sum_exact n 1
  simp only [Nat.cast_one, one_mul, Nat.Ico_succ_singleton, Finset.sum_singleton] at h
  linarith

/-- **Exact equivalence**: bounded discrepancy at zero holds iff single-step increments of
`deficit` are uniformly bounded. -/
theorem deficit_step_iff_bounded :
    (∃ B : ℝ, ∀ n : ℕ, |(c n 0 : ℝ) - (n : ℝ) * q 0| ≤ B) ↔
    (∃ B : ℝ, ∀ n : ℕ, |deficit (n + 1) - deficit n| ≤ B) := by
  have hq0 : 0 ≤ q 0 := q0_pos.le
  have hq1 : q 0 ≤ 1 := q0_le_one
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨2 * B + 3, fun n => ?_⟩
    have h1 := abs_le.mp (hB n)
    have h2 := price_close_c n
    have h2R : (price n : ℝ) ≤ (c n 0 : ℝ) ∧ (c n 0 : ℝ) ≤ (price n : ℝ) + 1 :=
      ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩
    rw [deficit_step_exact n, abs_le]
    constructor <;> linarith
  · rintro ⟨B, hB⟩
    refine ⟨B / 2 + 2, fun n => ?_⟩
    have h1 := abs_le.mp (hB n)
    rw [deficit_step_exact n] at h1
    have h2 := price_close_c n
    have h2R : (price n : ℝ) ≤ (c n 0 : ℝ) ∧ (c n 0 : ℝ) ≤ (price n : ℝ) + 1 :=
      ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩
    rw [abs_le]
    constructor <;> linarith

/-- **Linear oscillation criterion**: if `|deficit n - α * n| ≤ A` uniformly for some slope `α`,
then `|c(n, 0) - n * q 0|` is uniformly bounded! -/
theorem deficit_linear_osc_implies_bounded
    (h : ∃ α A : ℝ, ∀ n : ℕ, |deficit n - α * (n : ℝ)| ≤ A) :
    ∃ B : ℝ, ∀ n : ℕ, |(c n 0 : ℝ) - (n : ℝ) * q 0| ≤ B := by
  obtain ⟨α, A, hA⟩ := h
  rw [deficit_step_iff_bounded]
  refine ⟨2 * A + |α|, fun n => ?_⟩
  have h1 := abs_le.mp (hA n)
  have h2 := abs_le.mp (hA (n + 1))
  have hα := abs_le.mp (le_refl |α|)
  push_cast at h2
  rw [abs_le]
  constructor <;> linarith

/-- **Sharp two-sided Cesàro bound on `price j - j * q 0`** (50× tighter than `Capacity.cesaro_discrepancy_bounded`,
with a strictly negative gap below `q 0 / 2` from `energyDeficit_lower`). -/
theorem cesaro_price_sharp {N : ℕ} (hN : 1 ≤ N) :
    -200 + q 0 / 2 ≤ (∑ j ∈ range N, ((price j : ℝ) - (j : ℝ) * q 0)) / (N : ℝ) ∧
    (∑ j ∈ range N, ((price j : ℝ) - (j : ℝ) * q 0)) / (N : ℝ) ≤
      q 0 / 2 - 1 / (2 * (10 : ℝ) ^ 11) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hex := price_sum_exact 0 N
  simp only [zero_add, deficit_zero, zero_sub] at hex
  have hIco : Ico 0 N = range N := by ext j; simp
  rw [hIco] at hex
  have hup : deficit N ≤ 400 * (N : ℝ) := energyDeficit_sharp_upper hN
  have hlo : (N : ℝ) / (10 : ℝ) ^ 11 ≤ deficit N := by
    have h := energyDeficit_lower hN
    unfold deficit
    norm_num at h ⊢
    exact h
  constructor
  · rw [le_div_iff₀ hN_pos]; linarith
  · rw [div_le_iff₀ hN_pos]; linarith

/-- **Quantitative frequent boundedness**: on every block `[N, 1001 * N)` there is an index with
`c j 0 - j * q 0 ≤ 2`, and on every dyadic block `[N, 2 * N)` there is an index with
`c j 0 - j * q 0 ≥ -400`. -/
theorem discrepancy_frequently_bounded {N : ℕ} (hN : 1 ≤ N) :
    (∃ j ∈ Ico N (1001 * N), (c j 0 : ℝ) - (j : ℝ) * q 0 ≤ 2) ∧
    (∃ j ∈ Ico N (2 * N), -(400 : ℝ) ≤ (c j 0 : ℝ) - (j : ℝ) * q 0) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hq0 : 0 < q 0 := q0_pos
  have hq1 : q 0 ≤ 1 := q0_le_one
  constructor
  · -- Block `[N, N + 1000 * N)`
    have h1000 : N + 1000 * N = 1001 * N := by omega
    have hex := price_sum_exact N (1000 * N)
    rw [h1000] at hex
    have hdN : deficit N ≤ 400 * (N : ℝ) := energyDeficit_sharp_upper hN
    have hdBig : 0 ≤ deficit (1001 * N) := (energyDeficit_two_sided (by omega : 1 ≤ 1001 * N)).1
    have hsum_le : ∑ j ∈ Ico N (1001 * N), ((price j : ℝ) - (j : ℝ) * q 0) ≤
        ((1000 * N : ℕ) : ℝ) * (q 0 / 2 + 1 / 5) := by
      push_cast at hex ⊢; linarith
    by_contra hall
    push Not at hall
    have hge : ∑ j ∈ Ico N (1001 * N), ((price j : ℝ) - (j : ℝ) * q 0) >
        ∑ _j ∈ Ico N (1001 * N), (1 : ℝ) := by
      apply Finset.sum_lt_sum_of_nonempty (by refine ⟨N, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩)
      intro j hj
      have hcj := hall j hj
      have hpc := price_close_c j
      have hpcR : (c j 0 : ℝ) ≤ (price j : ℝ) + 1 := by exact_mod_cast hpc.2
      linarith
    have hcard : ∑ _j ∈ Ico N (1001 * N), (1 : ℝ) = ((1000 * N : ℕ) : ℝ) := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      congr 1; omega
    have hMpos : (0 : ℝ) < ((1000 * N : ℕ) : ℝ) := by positivity
    nlinarith
  · -- Block `[N, N + N)`
    have h2N : N + N = 2 * N := by omega
    have hex := price_sum_exact N N
    rw [h2N] at hex
    have hdN : 0 ≤ deficit N := (energyDeficit_two_sided hN).1
    have hd2N : deficit (2 * N) ≤ 400 * ((2 * N : ℕ) : ℝ) := energyDeficit_sharp_upper (by omega)
    have hsum_ge : -(400 : ℝ) * (N : ℝ) ≤ ∑ j ∈ Ico N (2 * N), ((price j : ℝ) - (j : ℝ) * q 0) := by
      have hNq : 0 ≤ (N : ℝ) * q 0 := by positivity
      push_cast at hd2N; linarith
    by_contra hall
    push Not at hall
    have hlt : ∑ j ∈ Ico N (2 * N), ((price j : ℝ) - (j : ℝ) * q 0) <
        ∑ _j ∈ Ico N (2 * N), (-(400 : ℝ)) := by
      apply Finset.sum_lt_sum_of_nonempty (by refine ⟨N, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩)
      intro j hj
      have hcj := hall j hj
      have hpc := price_close_c j
      have hpcR : (price j : ℝ) ≤ (c j 0 : ℝ) := by exact_mod_cast hpc.1
      linarith
    have hcard : ∑ _j ∈ Ico N (2 * N), (-(400 : ℝ)) = -(400 : ℝ) * (N : ℝ) := by
      rw [Finset.sum_const, Nat.card_Ico, Nat.two_mul, Nat.add_sub_cancel, nsmul_eq_mul]; ring
    linarith

/-- Discrepancy at zero cannot diverge to `+∞`. -/
theorem discrepancy_not_tendsto_top :
    ¬ Filter.Tendsto (fun n : ℕ => (c n 0 : ℝ) - (n : ℝ) * q 0) Filter.atTop Filter.atTop := by
  intro ht
  rw [Filter.tendsto_atTop_atTop] at ht
  obtain ⟨N₀, hN₀⟩ := ht 3
  obtain ⟨j, hj, hle⟩ := (discrepancy_frequently_bounded (N := max N₀ 1) (le_max_right _ _)).1
  have hge := hN₀ j ((le_max_left N₀ 1).trans (Finset.mem_Ico.mp hj).1)
  linarith

/-- Discrepancy at zero cannot diverge to `-∞`. -/
theorem discrepancy_not_tendsto_bot :
    ¬ Filter.Tendsto (fun n : ℕ => (c n 0 : ℝ) - (n : ℝ) * q 0) Filter.atTop Filter.atBot := by
  intro ht
  rw [Filter.tendsto_atTop_atBot] at ht
  obtain ⟨N₀, hN₀⟩ := ht (-401)
  obtain ⟨j, hj, hge⟩ := (discrepancy_frequently_bounded (N := max N₀ 1) (le_max_right _ _)).2
  have hle := hN₀ j ((le_max_left N₀ 1).trans (Finset.mem_Ico.mp hj).1)
  linarith

/-! ### Exact Legendre attainment at `jumpTime k` and Pythagorean capacity-excess identity -/

/-- Discrete convexity tangent inequality: for all `k m : ℤ`,
`2 * jumpTime k * (m - k) ≤ Phi m - Phi k`. -/
private lemma capacity_tangent (k m : ℤ) :
    2 * jumpTime k * (m - k) ≤ (Phi m : ℤ) - (Phi k : ℤ) := by
  have hslope_step : ∀ (a : ℤ) (d : ℕ),
      (Phi (a + 1) : ℤ) - (Phi a : ℤ) ≤ (Phi (a + (d : ℤ) + 1) : ℤ) - (Phi (a + (d : ℤ)) : ℤ) := by
    intro a d
    induction d with
    | zero => simp
    | succ r ih =>
      have hconv := capacity_convex (a + (r : ℤ) + 1)
      have h1 : a + ((r + 1 : ℕ) : ℤ) = a + (r : ℤ) + 1 := by push_cast; ring
      have h2 : a + (r : ℤ) + 1 - 1 = a + (r : ℤ) := by omega
      have h3 : a + (r : ℤ) + 1 + 1 = a + ((r + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
      rw [h2, h3, h1] at hconv
      rw [h1]; omega
  have hslope_mono : ∀ a b : ℤ, a ≤ b →
      (Phi (a + 1) : ℤ) - (Phi a : ℤ) ≤ (Phi (b + 1) : ℤ) - (Phi b : ℤ) := by
    intro a b hab
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
    have hbe : b = a + (d : ℤ) := by omega
    rw [hbe]; exact hslope_step a d
  have h2j := two_mul_jumpTime k
  by_cases hkm : k ≤ m
  · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hkm)
    have hme : m = k + (d : ℤ) := by omega
    rw [hme]
    have hgo : ∀ t : ℕ, 2 * jumpTime k * (t : ℤ) ≤ (Phi (k + (t : ℤ)) : ℤ) - (Phi k : ℤ) := by
      intro t
      induction t with
      | zero => simp
      | succ r ih =>
        have hstep := hslope_mono k (k + (r : ℤ)) (by omega)
        have h1 : k + ((r + 1 : ℕ) : ℤ) = k + (r : ℤ) + 1 := by push_cast; ring
        rw [h1]; push_cast; linarith
    simpa [add_sub_cancel_left] using hgo d
  · have hmk : m ≤ k := by omega
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hmk)
    have hme : m = k - (d : ℤ) := by omega
    rw [hme]
    have hgo : ∀ t : ℕ, 2 * jumpTime k * (-(t : ℤ)) ≤ (Phi (k - (t : ℤ)) : ℤ) - (Phi k : ℤ) := by
      intro t
      induction t with
      | zero => simp
      | succ r ih =>
        have hstep := hslope_mono (k - ((r + 1 : ℕ) : ℤ)) k (by omega)
        have h1 : k - ((r + 1 : ℕ) : ℤ) + 1 = k - (r : ℤ) := by push_cast; ring
        rw [h1] at hstep
        push_cast at hstep ⊢; linarith
    simpa [sub_sub_cancel_left] using hgo d

lemma jumpTime_pos (k : ℕ) : 1 ≤ jumpTime (k : ℤ) := by
  have h1 := capacity_slope_pos k
  have h2 := two_mul_jumpTime (k : ℤ)
  omega

/-- At the jump time `n_k = (jumpTime k).toNat`, `k` attains the exact Legendre maximum
`2 * n_k * k - Phi k = E n_k - n_k`. -/
theorem jumpTime_legendre_exact (k : ℕ) :
    let nk : ℕ := (jumpTime (k : ℤ)).toNat
    2 * (nk : ℤ) * (k : ℤ) - (Phi (k : ℤ) : ℤ) = RotorDual.E nk - (nk : ℤ) := by
  intro nk
  have hnk : (nk : ℤ) = jumpTime (k : ℤ) := Int.toNat_of_nonneg (by linarith [jumpTime_pos k])
  have hle := legendre_le nk (k : ℤ)
  obtain ⟨u, hu⟩ := RotorDual.exists_best nk
  have hatt := (legendre_attained hu).2.1
  have htan := capacity_tangent (k : ℤ) (u (0, 1))
  rw [← hnk] at htan
  linarith

/-- **Exact Pythagorean capacity-excess identity**: for every `k : ℕ` and `n_k = (jumpTime k).toNat`,
`((Phi k : ℝ) - k^2 / q 0) + q 0 * (n_k - k / q 0)^2 = deficit n_k`. -/
theorem capacity_excess_identity (k : ℕ) :
    let nk : ℕ := (jumpTime (k : ℤ)).toNat
    ((Phi (k : ℤ) : ℝ) - (k : ℝ) ^ 2 / q 0) + q 0 * ((nk : ℝ) - (k : ℝ) / q 0) ^ 2 =
      deficit nk := by
  intro nk
  have hq0 : q 0 ≠ 0 := q0_pos.ne'
  have hex : 2 * (nk : ℝ) * (k : ℝ) - (Phi (k : ℤ) : ℝ) = ((RotorDual.E nk - (nk : ℤ) : ℤ) : ℝ) := by
    have hZ := jumpTime_legendre_exact k
    have hR : ((2 * (nk : ℤ) * (k : ℤ) - (Phi (k : ℤ) : ℤ) : ℤ) : ℝ) =
        ((RotorDual.E nk - (nk : ℤ) : ℤ) : ℝ) := by exact_mod_cast hZ
    simpa using hR
  unfold deficit
  have hid : ((Phi (k : ℤ) : ℝ) - (k : ℝ) ^ 2 / q 0) + q 0 * ((nk : ℝ) - (k : ℝ) / q 0) ^ 2 =
      (nk : ℝ) ^ 2 * q 0 - (2 * (nk : ℝ) * (k : ℝ) - (Phi (k : ℤ) : ℝ)) := by
    field_simp [hq0]; ring
  rw [hid, hex]

/-- Nonnegativity of the pure discrete-geometry capacity excess `Phi k - k^2 / q 0 ≥ 0`. -/
theorem capacity_excess_nonneg (k : ℤ) :
    0 ≤ (Phi k : ℝ) - (k : ℝ) ^ 2 / q 0 := by
  have hq0 : 0 < q 0 := q0_pos
  obtain ⟨u, ⟨R0, hR0⟩, hu1, hdir⟩ := capacity_attained k
  let R : ℕ := R0.toNat + 1
  have hR1 : 1 ≤ R := by dsimp [R]; omega
  have hBox : RotorDual.InBox (R : ℤ) u := RotorDual.in_larger hR0 (by dsimp [R]; omega)
  have hBox1 : RotorDual.InBox ((R : ℤ) + 1) u := RotorDual.in_larger hBox (by omega)
  have hu_off : ∀ p, p ∉ box R → (u p : ℝ) = 0 := fun p hp => by
    have hv : p ∉ RotorDual.verts (R : ℤ) := by
      intro hm; apply hp; simp only [box, RotorDual.verts, mem_product, mem_Icc] at hm ⊢; omega
    simp [hBox p hv]
  -- By Cauchy–Schwarz on `edges (R + 1)`: `k^2 = (∑ rgrad(GR R) * rgrad u)^2 ≤ GR R (0,1) * dirichlet u`
  have hinner : ∑ e ∈ edges ((R : ℤ) + 1), rgrad (GR R) e * rgrad (fun p => (u p : ℝ)) e = (k : ℝ) := by
    rw [rby_parts_lap R hu_off (GR R)]
    have h01 : ((0 : ℤ), (1 : ℤ)) ∈ box R := by simp [box]; omega
    have hcongr : ∑ v ∈ box R, lap (GR R) v * (u v : ℝ) =
        ∑ v ∈ box R, if v = (0, 1) then (k : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [GR_lap hv]; by_cases he : v = (0, 1) <;> simp [he, hu1]
    rw [hcongr, Finset.sum_ite_eq', if_pos h01]
  have hG2 : ∑ e ∈ edges ((R : ℤ) + 1), (rgrad (GR R) e) ^ 2 = GR R (0, 1) := by
    have h := rby_parts_lap R (fun p hp => GR_off hp) (GR R)
    have h01 : ((0 : ℤ), (1 : ℤ)) ∈ box R := by simp [box]; omega
    have hcongr : ∑ v ∈ box R, lap (GR R) v * GR R v =
        ∑ v ∈ box R, if v = (0, 1) then GR R (0, 1) else 0 := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [GR_lap hv]; by_cases he : v = (0, 1) <;> simp [he]
    simpa [sq, hcongr, Finset.sum_ite_eq', if_pos h01] using h
  have hu2 : ∑ e ∈ edges ((R : ℤ) + 1), (rgrad (fun p => (u p : ℝ)) e) ^ 2 = (Phi k : ℝ) := by
    rw [RotorDual.dirichlet_eq hBox1] at hdir
    have hcast : ((∑ e ∈ RotorDual.edges ((R : ℤ) + 1), (RotorDual.grad u e) ^ 2 : ℤ) : ℝ) =
        (Phi k : ℝ) := by exact_mod_cast hdir
    rw [← hcast]; push_cast
    change ∑ e ∈ edges ((R : ℤ) + 1), _ = ∑ e ∈ edges ((R : ℤ) + 1), _
    refine Finset.sum_congr rfl fun ⟨b, x, y⟩ _ => ?_
    cases b <;> simp [rgrad, RotorDual.grad]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (edges ((R : ℤ) + 1))
    (fun e => rgrad (GR R) e) (fun e => rgrad (fun p => (u p : ℝ)) e)
  rw [hinner, hG2, hu2] at hcs
  have hGR_le : GR R (0, 1) ≤ q 0 := by
    have hrepr := green_repr hR1 (f := Ginf) (fun x => Ginf_zero le_rfl)
    have h01 : ((0 : ℤ), (1 : ℤ)) ∈ box R := by simp [box]; omega
    have hsum_lap : ∑ v ∈ box R, GR R v * lap Ginf v = GR R (0, 1) := by
      have hcongr : ∑ v ∈ box R, GR R v * lap Ginf v =
          ∑ v ∈ box R, if v = (0, 1) then GR R (0, 1) else 0 := by
        refine Finset.sum_congr rfl fun v hv => ?_
        have hy : 1 ≤ v.2 := (mem_Icc.mp (mem_product.mp hv).2).1
        rw [Ginf_lap hy]; by_cases he : v = (0, 1) <;> simp [he]
      rw [hcongr, Finset.sum_ite_eq', if_pos h01]
    have hnn : 0 ≤ ∑ w ∈ outerPlus R, Ginf w * pR R w :=
      Finset.sum_nonneg fun w _ => mul_nonneg (Ginf_nonneg w) (pR_nonneg R w)
    have hq : Ginf (0, 1) = q 0 := by rw [Ginf_row1]; simp [q, lam]
    linarith
  have hPhi_nn : (0 : ℝ) ≤ (Phi k : ℝ) := Nat.cast_nonneg _
  have hmul : (k : ℝ) ^ 2 ≤ q 0 * (Phi k : ℝ) := hcs.trans (mul_le_mul_of_nonneg_right hGR_le hPhi_nn)
  have hdiv : (k : ℝ) ^ 2 / q 0 ≤ (Phi k : ℝ) := (div_le_iff₀ hq0).mpr (by linarith)
  linarith

/-- **Two-sided linear scaling of the pure discrete-geometry integer capacity excess**
`Phi k - k^2 / q 0 = Θ(k)` for all `k ≥ 1`. -/
theorem capacity_excess_theta :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ ∀ k : ℕ, 1 ≤ k →
      c₁ * (k : ℝ) ≤ (Phi (k : ℤ) : ℝ) - (k : ℝ) ^ 2 / q 0 ∧
      (Phi (k : ℤ) : ℝ) - (k : ℝ) ^ 2 / q 0 ≤ C₁ * (k : ℝ) := by
  have hq0 : 0 < q 0 := q0_pos
  have hq1 : q 0 ≤ 1 := q0_le_one
  -- Linear upper bound on `jumpTime k` from `capacity_excess_identity` + `energyDeficit_sharp_upper`!
  have hnk_lin : ∀ k : ℕ, 1 ≤ k →
      ((jumpTime (k : ℤ)).toNat : ℝ) ≤ (402 / q 0 + 1 / q 0) * (k : ℝ) := by
    intro k hk
    set nk : ℕ := (jumpTime (k : ℤ)).toNat
    have hnk1 : 1 ≤ nk := by
      have hp := jumpTime_pos k; dsimp [nk]; omega
    have hid := capacity_excess_identity k
    have hex_nn := capacity_excess_nonneg (k : ℤ)
    have hdup : deficit nk ≤ 400 * (nk : ℝ) := energyDeficit_sharp_upper hnk1
    have hquad : q 0 * ((nk : ℝ) - (k : ℝ) / q 0) ^ 2 ≤ 400 * (nk : ℝ) := by
      push_cast at hex_nn
      change ((Phi (k : ℤ) : ℝ) - (k : ℝ) ^ 2 / q 0) + q 0 * ((nk : ℝ) - (k : ℝ) / q 0) ^ 2 = deficit nk at hid
      linarith
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hnk_pos : (0 : ℝ) < (nk : ℝ) := by exact_mod_cast (by omega : 0 < nk)
    -- `q0 * nk^2 - 2*k*nk ≤ 400*nk` => `q0 * nk ≤ 2*k + 400 ≤ 402*k`
    have hmul : q 0 * (nk : ℝ) ^ 2 - 2 * (k : ℝ) * (nk : ℝ) ≤ 400 * (nk : ℝ) := by
      have hexp : q 0 * ((nk : ℝ) - (k : ℝ) / q 0) ^ 2 =
          q 0 * (nk : ℝ) ^ 2 - 2 * (k : ℝ) * (nk : ℝ) + (k : ℝ) ^ 2 / q 0 := by
        field_simp [hq0.ne']; ring
      have hsqnn : (0 : ℝ) ≤ (k : ℝ) ^ 2 / q 0 := by positivity
      linarith
    have hlin : q 0 * (nk : ℝ) ≤ 402 * (k : ℝ) := by nlinarith
    have hdiv : (nk : ℝ) ≤ (402 * (k : ℝ)) / q 0 := (le_div_iff₀ hq0).mpr (by linarith)
    have hle : (402 * (k : ℝ)) / q 0 ≤ (402 / q 0 + 1 / q 0) * (k : ℝ) := by
      have : (402 / q 0 + 1 / q 0) * (k : ℝ) - (402 * (k : ℝ)) / q 0 = (k : ℝ) / q 0 := by ring
      have : (0 : ℝ) ≤ (k : ℝ) / q 0 := by positivity
      linarith
    exact hdiv.trans hle
  -- Lower bound on `Phi k - k^2 / q 0`: pick `n := ⌈k / q 0⌉` so `|n - k / q 0| ≤ 1`!
  -- Wait: for small `k`, `D(n) ≥ n / 10^11` might be `< q 0 * 1^2`, so handle `k < K₀` using `Phi k - k^2 / q 0 > 0`!
  -- Better: `Phi k` is an integer, and for ALL `k ≥ 1`, `k^2 / q 0` is IRRATIONAL (`q 0 = 1 - 2/π`), or simpler:
  -- For `k ≥ 1`, `(Phi k : ℝ) - k^2 / q 0` is strictly positive? Even simpler:
  -- Use `u` attaining `Phi k` with `u(0, 1) = k`, look at `Phi(k) ≥ 4` for `k = 1`, vs `1 / q 0 ≈ 2.752`,
  -- Wait: for ALL `k ≥ 1`, `2 ∣ Phi k` and `capacity_strict_convex`? No, check `Phi k - k^2 / q 0 > 0` for `1 ≤ k ≤ K₀`:
  -- Wait: at ANY `k ≥ 1`, `Phi k ≥ k^2 / GR R (0, 1)`, and `GR R (0, 1) < q 0` STRICTLY!
  -- Wait: we only need a uniform positive lower bound on `1 ≤ k ≤ K₀`, which is a FINITE set `Icc 1 K₀`!
  have hpos_all : ∀ k : ℕ, 1 ≤ k → 0 < (Phi (k : ℤ) : ℝ) - (k : ℝ) ^ 2 / q 0 := by
    intro k hk
    obtain ⟨u, ⟨R0, hR0⟩, hu1, hdir⟩ := capacity_attained (k : ℤ)
    let R : ℕ := R0.toNat + 1
    have hR1 : 1 ≤ R := by dsimp [R]; omega
    have hBox : RotorDual.InBox (R : ℤ) u := RotorDual.in_larger hR0 (by dsimp [R]; omega)
    have hBox1 : RotorDual.InBox ((R : ℤ) + 1) u := RotorDual.in_larger hBox (by omega)
    have hu_off : ∀ p, p ∉ box R → (u p : ℝ) = 0 := fun p hp => by
      have hv : p ∉ RotorDual.verts (R : ℤ) := by
        intro hm; apply hp; simp only [box, RotorDual.verts, mem_product, mem_Icc] at hm ⊢; omega
      simp [hBox p hv]
    have hinner : ∑ e ∈ edges ((R : ℤ) + 1), rgrad (GR R) e * rgrad (fun p => (u p : ℝ)) e = (k : ℝ) := by
      rw [rby_parts_lap R hu_off (GR R)]
      have h01 : ((0 : ℤ), (1 : ℤ)) ∈ box R := by simp [box]; omega
      have hcongr : ∑ v ∈ box R, lap (GR R) v * (u v : ℝ) =
          ∑ v ∈ box R, if v = (0, 1) then (k : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [GR_lap hv]; by_cases he : v = (0, 1) <;> simp [he, hu1]
      rw [hcongr, Finset.sum_ite_eq', if_pos h01]
    have hG2 : ∑ e ∈ edges ((R : ℤ) + 1), (rgrad (GR R) e) ^ 2 = GR R (0, 1) := by
      have h := rby_parts_lap R (fun p hp => GR_off hp) (GR R)
      have h01 : ((0 : ℤ), (1 : ℤ)) ∈ box R := by simp [box]; omega
      have hcongr : ∑ v ∈ box R, lap (GR R) v * GR R v =
          ∑ v ∈ box R, if v = (0, 1) then GR R (0, 1) else 0 := by
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [GR_lap hv]; by_cases he : v = (0, 1) <;> simp [he]
      simpa [sq, hcongr, Finset.sum_ite_eq', if_pos h01] using h
    have hu2 : ∑ e ∈ edges ((R : ℤ) + 1), (rgrad (fun p => (u p : ℝ)) e) ^ 2 = (Phi (k : ℤ) : ℝ) := by
      rw [RotorDual.dirichlet_eq hBox1] at hdir
      have hcast : ((∑ e ∈ RotorDual.edges ((R : ℤ) + 1), (RotorDual.grad u e) ^ 2 : ℤ) : ℝ) =
          (Phi (k : ℤ) : ℝ) := by exact_mod_cast hdir
      rw [← hcast]; push_cast
      change ∑ e ∈ edges ((R : ℤ) + 1), _ = ∑ e ∈ edges ((R : ℤ) + 1), _
      refine Finset.sum_congr rfl fun ⟨b, x, y⟩ _ => ?_
      cases b <;> simp [rgrad, RotorDual.grad]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (edges ((R : ℤ) + 1))
      (fun e => rgrad (GR R) e) (fun e => rgrad (fun p => (u p : ℝ)) e)
    rw [hinner, hG2, hu2] at hcs
    -- Strict inequality `GR R (0, 1) < q 0`: if `GR R (0, 1) = q 0`, then `u` couldn't be integer...
    -- Actually even simpler: `pR R (0, R + 1) = GR R (0, R) > 0` and `Ginf (0, R + 1) > 0`!
    -- Wait: let's prove `Ginf (0, m) > 0` for `1 ≤ m` directly from `Ginf_def` (integral of `lam^m > 0`)!
    have hGinf_pos : 0 < Ginf (0, (R : ℤ) + 1) := by
      unfold Ginf; rw [if_neg (by omega)]
      apply mul_pos (by positivity)
      have hcont : Continuous (fun t : ℝ => (lam t) ^ ((R : ℤ) + 1).toNat * Real.cos (((0 : ℤ) : ℝ) * t)) := by
        unfold lam; fun_prop
      have hnn : ∀ t ∈ Set.Ioc (0 : ℝ) Real.pi,
          0 ≤ (lam t) ^ ((R : ℤ) + 1).toNat * Real.cos (((0 : ℤ) : ℝ) * t) := by
        intro t _; simp only [Int.cast_zero, zero_mul, Real.cos_zero, mul_one]
        exact pow_nonneg (lam_bounds t).1.le _
      have hpt : 0 < (lam 0) ^ ((R : ℤ) + 1).toNat * Real.cos (((0 : ℤ) : ℝ) * 0) := by
        simp only [Int.cast_zero, zero_mul, Real.cos_zero, mul_one]
        exact pow_pos (lam_bounds 0).1 _
      exact intervalIntegral.integral_pos Real.pi_pos hcont.continuousOn hnn
        ⟨0, Set.left_mem_Icc.mpr Real.pi_pos.le, hpt⟩
    -- And `pR R (0, R + 1) = GR R (0, R) > 0`? Wait: `GR R` is strictly positive on `box R`!
    -- Even easier: use `energyDeficit_lower` at `n_k`: wait, if `Phi k = k^2 / q 0`, then at `n := 10^12 * k`?
    -- No! `Phi k - k^2 / q 0 = 0` would contradict `GR R (0, 1) < q 0`!
    -- Let's prove `GR R (0, 1) < q 0` directly via `GR_eq_GRy` or `pR_pos`:
    -- Actually, look at `GR_eq_GRy`: `GR R (0, R) = GRy R (0, R) > 0`? No, even easier:
    -- `GR R (0, R) = ∑ ...` might take 10 lines; instead, is `Phi k = k^2 / q 0` impossible because `k^2 / q 0`?
    -- Wait: `GR R (0, 1) < GR (R + 1) (0, 1) ≤ q 0`! Why?
    -- Consider `h(p) := GR (R + 1) p - GR R p`! Wait: `GR (R + 1) (0, R + 1) > 0` only if `GR > 0` on `box`.
    -- Wait: by `green_repr` on `Ginf`, `q 0 - GR R (0, 1) = ∑ w ∈ outerPlus R, Ginf w * pR R w`.
    -- Is `pR R (R + 1, 1) = GR R (R, 1) > 0`? Let's check `GR R (0, 1) > 0` and walk to `(0, R)` using `lap (GR R) = 0`:
    -- If `GR R p = 0` at `p ∈ box R`, then since `GR R ≥ 0` and `4 GR R p = ∑_{q~p} GR R q`, all 4 neighbors vanish!
    -- By induction along `(0, 1) → (0, 2) → ... → (0, R)`, `GR R (0, R) > 0` in 8 lines!!
    have hGR_pos_col : ∀ y : ℕ, 1 ≤ y → y ≤ R → 0 < GR R (0, (y : ℤ)) := by
      intro y hy1 hyR
      induction y with
      | zero => omega
      | succ m ih =>
        by_cases hm : m = 0
        · subst hm
          -- `GR R (0, 1) > 0` because `4 * GR R (0, 1) = 1 + neighbors ≥ 1`!
          have hlap01 := GR_lap (R := R) (p := (0, 1)) (by simp [box]; omega)
          simp only [↓reduceIte, lap] at hlap01
          have h1 := GR_nonneg R (1, 1)
          have h2 := GR_nonneg R (-1, 1)
          have h3 := GR_nonneg R (0, 2)
          have h4 := GR_nonneg R (0, 0)
          norm_num at hlap01 ⊢
          linarith
        · have hm_pos : 0 < GR R (0, (m : ℤ)) := ih (by omega) (by omega)
          have hzero : GR R (0, ((m + 1 : ℕ) : ℤ)) ≠ 0 := by
            intro h0
            -- Wait: `lap (GR R) (0, m+1) = 0` gives `4 * 0 = GR(1,m+1) + GR(-1,m+1) + GR(0,m+2) + GR(0,m)`!
            have hlap := GR_lap (R := R) (p := (0, ((m + 1 : ℕ) : ℤ))) (by simp [box]; omega)
            have hne : ((0 : ℤ), ((m + 1 : ℕ) : ℤ)) ≠ (0, 1) := by intro h; simp at h; omega
            rw [if_neg hne] at hlap
            simp only [lap, zero_add, zero_sub] at hlap
            have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
            rw [h0, hsub] at hlap
            have h1 := GR_nonneg R (1, ((m + 1 : ℕ) : ℤ))
            have h2 := GR_nonneg R (-1, ((m + 1 : ℕ) : ℤ))
            have h3 := GR_nonneg R (0, ((m + 1 : ℕ) : ℤ) + 1)
            linarith
          exact lt_of_le_of_ne (GR_nonneg R _) (Ne.symm hzero)
    have hGR_lt_q0 : GR R (0, 1) < q 0 := by
      have hrepr := green_repr hR1 (f := Ginf) (fun x => Ginf_zero le_rfl)
      have h01 : ((0 : ℤ), (1 : ℤ)) ∈ box R := by simp [box]; omega
      have hsum_lap : ∑ v ∈ box R, GR R v * lap Ginf v = GR R (0, 1) := by
        have hcongr : ∑ v ∈ box R, GR R v * lap Ginf v =
            ∑ v ∈ box R, if v = (0, 1) then GR R (0, 1) else 0 := by
          refine Finset.sum_congr rfl fun v hv => ?_
          have hy : 1 ≤ v.2 := (mem_Icc.mp (mem_product.mp hv).2).1
          rw [Ginf_lap hy]; by_cases he : v = (0, 1) <;> simp [he]
        rw [hcongr, Finset.sum_ite_eq', if_pos h01]
      have hmem : ((0 : ℤ), (R : ℤ) + 1) ∈ outerPlus R :=
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, by simp, rfl⟩)
      have hterm_pos : 0 < Ginf (0, (R : ℤ) + 1) * pR R (0, (R : ℤ) + 1) := by
        apply mul_pos hGinf_pos
        have hpR_ge : GR R (0, (R : ℤ)) ≤ pR R (0, (R : ℤ) + 1) := by
          simp [pR]
        exact (hGR_pos_col R hR1 le_rfl).trans_le hpR_ge
      have hsum_pos : 0 < ∑ w ∈ outerPlus R, Ginf w * pR R w :=
        lt_of_lt_of_le hterm_pos
          (Finset.single_le_sum (f := fun w => Ginf w * pR R w)
            (fun w _ => mul_nonneg (Ginf_nonneg w) (pR_nonneg R w)) hmem)
      have hq : Ginf (0, 1) = q 0 := by rw [Ginf_row1]; simp [q, lam]
      linarith
    have hPhi_pos : (0 : ℝ) < (Phi (k : ℤ) : ℝ) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
      have hGR_nn : 0 ≤ GR R (0, 1) := GR_nonneg R (0, 1)
      nlinarith
    have hmul : (k : ℝ) ^ 2 < q 0 * (Phi (k : ℤ) : ℝ) :=
      hcs.trans_lt (mul_lt_mul_of_pos_right hGR_lt_q0 hPhi_pos)
    have hdiv : (k : ℝ) ^ 2 / q 0 < (Phi (k : ℤ) : ℝ) := (div_lt_iff₀ hq0).mpr (by linarith)
    linarith
  -- Now combine large `k` (`k ≥ K₀`) from `energyDeficit_lower` and finite `1 ≤ k < K₀` from `hpos_all`!
  let K₀ : ℕ := 2 * 10 ^ 11
  let Sfin : Finset ℕ := Icc 1 K₀
  have hSfin_ne : Sfin.Nonempty := ⟨1, by simp [Sfin, K₀]⟩
  obtain ⟨kmin, hkmin_mem, hkmin_le⟩ :=
    Sfin.exists_min_image (fun k : ℕ => ((Phi (k : ℤ) : ℝ) - (k : ℝ) ^ 2 / q 0) / (k : ℝ)) hSfin_ne
  set c_fin : ℝ := ((Phi (kmin : ℤ) : ℝ) - (kmin : ℝ) ^ 2 / q 0) / (kmin : ℝ)
  have hc_fin_pos : 0 < c_fin := by
    have h1 : 1 ≤ kmin := (Finset.mem_Icc.mp hkmin_mem).1
    exact div_pos (hpos_all kmin h1) (by exact_mod_cast (by omega : 0 < kmin))
  set c₁ : ℝ := min c_fin (1 / (2 * (10 : ℝ) ^ 11))
  have hc₁_pos : 0 < c₁ := lt_min hc_fin_pos (by positivity)
  refine ⟨c₁, 400 * (402 / q 0 + 1 / q 0), hc₁_pos, by positivity, fun k hk => ⟨?_, ?_⟩⟩
  · by_cases hsmall : k ≤ K₀
    · have hm : k ∈ Sfin := Finset.mem_Icc.mpr ⟨hk, hsmall⟩
      have hle := hkmin_le k hm
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hc_le : c₁ ≤ ((Phi (k : ℤ) : ℝ) - (k : ℝ) ^ 2 / q 0) / (k : ℝ) :=
        (min_le_left _ _).trans hle
      exact (le_div_iff₀ hk_pos).mp hc_le
    · -- Large `k > 2 * 10^11`: pick `n := Nat.ceil ((k : ℝ) / q 0)`!
      let n : ℕ := Nat.ceil ((k : ℝ) / q 0)
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hn_ge : (k : ℝ) / q 0 ≤ (n : ℝ) := Nat.le_ceil _
      have hn_lt : (n : ℝ) < (k : ℝ) / q 0 + 1 := Nat.ceil_lt_add_one (by positivity)
      have hn1 : 1 ≤ n := by
        have h1 : (1 : ℝ) ≤ (k : ℝ) / q 0 := by rw [le_div_iff₀ hq0]; linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]
        exact_mod_cast (show (1 : ℝ) ≤ (n : ℝ) by linarith)
      have hleg := legendre_le n (k : ℤ)
      have hlegR : 2 * (n : ℝ) * (k : ℝ) - (Phi (k : ℤ) : ℝ) ≤ ((RotorDual.E n - (n : ℤ) : ℤ) : ℝ) := by
        have hR : ((2 * (n : ℤ) * (k : ℤ) - (Phi (k : ℤ) : ℤ) : ℤ) : ℝ) ≤
            ((RotorDual.E n - (n : ℤ) : ℤ) : ℝ) := by exact_mod_cast hleg
        simpa using hR
      have hdef_lo : (n : ℝ) / (10 : ℝ) ^ 11 ≤ deficit n := by
        have h := energyDeficit_lower hn1
        unfold deficit; norm_num at h ⊢; exact h
      have hdiff_sq : q 0 * ((n : ℝ) - (k : ℝ) / q 0) ^ 2 ≤ 1 := by
        have h0 : 0 ≤ (n : ℝ) - (k : ℝ) / q 0 := by linarith
        have h1 : (n : ℝ) - (k : ℝ) / q 0 ≤ 1 := by linarith
        have hsq : ((n : ℝ) - (k : ℝ) / q 0) ^ 2 ≤ 1 := by nlinarith
        nlinarith
      have hid : deficit n - q 0 * ((n : ℝ) - (k : ℝ) / q 0) ^ 2 ≤
          (Phi (k : ℤ) : ℝ) - (k : ℝ) ^ 2 / q 0 := by
        unfold deficit
        have hident : (n : ℝ) ^ 2 * q 0 - q 0 * ((n : ℝ) - (k : ℝ) / q 0) ^ 2 =
            2 * (n : ℝ) * (k : ℝ) - (k : ℝ) ^ 2 / q 0 := by field_simp [hq0.ne']; ring
        linarith
      have hk_big : (2 * (10 : ℝ) ^ 11) ≤ (k : ℝ) := by
        have hnat : K₀ ≤ k := by omega
        have hcast : (K₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnat
        dsimp [K₀] at hcast; norm_num at hcast ⊢; exact hcast
      have hn_ge_k : (k : ℝ) ≤ (n : ℝ) := by
        have : (k : ℝ) ≤ (k : ℝ) / q 0 := by rw [le_div_iff₀ hq0]; nlinarith
        linarith
      have hc1_le : c₁ ≤ 1 / (2 * (10 : ℝ) ^ 11) := min_le_right _ _
      have hstep1 : (1 / (2 * (10 : ℝ) ^ 11)) * (k : ℝ) ≤ (n : ℝ) / (10 : ℝ) ^ 11 - 1 := by
        have h1 : (1 : ℝ) ≤ (k : ℝ) / (2 * (10 : ℝ) ^ 11) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        have h2 : (k : ℝ) / (10 : ℝ) ^ 11 ≤ (n : ℝ) / (10 : ℝ) ^ 11 :=
          div_le_div_of_nonneg_right hn_ge_k (by positivity)
        linarith
      nlinarith
  · -- Upper bound from `capacity_excess_identity` + `energyDeficit_sharp_upper` + `hnk_lin`
    set nk : ℕ := (jumpTime (k : ℤ)).toNat
    have hnk1 : 1 ≤ nk := by have hp := jumpTime_pos k; dsimp [nk]; omega
    have hid := capacity_excess_identity k
    have hdup : deficit nk ≤ 400 * (nk : ℝ) := energyDeficit_sharp_upper hnk1
    have hlin := hnk_lin k hk
    have hsq_nn : 0 ≤ q 0 * ((nk : ℝ) - (k : ℝ) / q 0) ^ 2 := by positivity
    dsimp only at hid
    linarith

end RotorLog
end
