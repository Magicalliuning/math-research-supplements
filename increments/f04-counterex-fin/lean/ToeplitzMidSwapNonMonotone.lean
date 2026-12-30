import OMAStatements.S_oeis_a369831
import OMAStatements.S_oeis_a369833

/-!
# Non-Monotonicity of Equal-Multiplicity Midpoint Swaps in Symmetric Toeplitz Permanents

For even order `n = 6`, both band `0` (main diagonal) and band `3` (`|i - j| = 3`)
appear exactly `6` times in the symmetric Toeplitz matrix. Despite having identical
entry multiplicity, swapping the entries at bands `0` and `3` (with `σ 0 < σ 3`)
does NOT have a definite sign on `(toeplitz σ).permanent`, for EITHER `1..6`
(OEIS A369831) OR the first six primes `2, 3, 5, 7, 11, 13` (OEIS A369833).

All witnesses are kernel-certified against the exact upstream definitions
`OMA.S_oeis_a369831.toeplitz` and `OMA.S_oeis_a369833.toeplitz` using only standard
axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace F04.Toeplitz

/-- Recursive Laplace expansion of the permanent along column 0. -/
def permRec : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℤ → ℤ
  | 0, _ => 1
  | _ + 1, M => ∑ i : Fin (_ + 1), M i 0 * permRec (M.submatrix (fun k => Equiv.swap 0 i k.succ) Fin.succ)

lemma permanent_eq_permRec : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ),
    M.permanent = permRec M
  | 0, M => by
    simp [Matrix.permanent, permRec]
  | n + 1, M => by
    unfold Matrix.permanent permRec
    rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← permanent_eq_permRec (M.submatrix (fun k => Equiv.swap 0 i k.succ) Fin.succ)]
    unfold Matrix.permanent
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Fin.prod_univ_succ]
    congr 1
    · simp [Equiv.Perm.decomposeFin_symm_apply_zero]
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp [Equiv.Perm.decomposeFin_symm_apply_succ, Matrix.submatrix_apply]

/-- Computable table of the first 6 primes (`Nat.nth Nat.Prime k` for `k < 6`). -/
def p6 : ℕ → ℤ
  | 0 => 2
  | 1 => 3
  | 2 => 5
  | 3 => 7
  | 4 => 11
  | _ => 13

lemma nth_prime_eq_p6 (k : ℕ) (hk : k < 6) : ((Nat.nth Nat.Prime k : ℕ) : ℤ) = p6 k := by
  have h0 : Nat.nth Nat.Prime 0 = 2 := by
    have hc : Nat.count Nat.Prime 2 = 0 := by decide
    rw [← hc]; exact Nat.nth_count (by decide)
  have h1 : Nat.nth Nat.Prime 1 = 3 := by
    have hc : Nat.count Nat.Prime 3 = 1 := by decide
    rw [← hc]; exact Nat.nth_count (by decide)
  have h2 : Nat.nth Nat.Prime 2 = 5 := by
    have hc : Nat.count Nat.Prime 5 = 2 := by decide
    rw [← hc]; exact Nat.nth_count (by decide)
  have h3 : Nat.nth Nat.Prime 3 = 7 := by
    have hc : Nat.count Nat.Prime 7 = 3 := by decide
    rw [← hc]; exact Nat.nth_count (by decide)
  have h4 : Nat.nth Nat.Prime 4 = 11 := by
    have hc : Nat.count Nat.Prime 11 = 4 := by decide
    rw [← hc]; exact Nat.nth_count (by decide)
  have h5 : Nat.nth Nat.Prime 5 = 13 := by
    have hc : Nat.count Nat.Prime 13 = 5 := by decide
    rw [← hc]; exact Nat.nth_count (by decide)
  interval_cases k <;> simp [p6, h0, h1, h2, h3, h4, h5]

def toeplitz6_p (σ : Equiv.Perm (Fin 6)) : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j =>
    p6 (σ ⟨(i : ℕ) - j + ((j : ℕ) - i), by have := i.isLt; have := j.isLt; omega⟩ : ℕ)

lemma toeplitz33_eq_p6 (σ : Equiv.Perm (Fin 6)) :
    OMA.S_oeis_a369833.toeplitz σ = toeplitz6_p σ := by
  ext i j
  simp only [OMA.S_oeis_a369833.toeplitz, toeplitz6_p, Matrix.of_apply]
  exact nth_prime_eq_p6 _ (σ _).isLt

def σId : Equiv.Perm (Fin 6) := 1

-- Maps 0↦0, 1↦2, 2↦4, 3↦3, 4↦1, 5↦5
def σNeg31 : Equiv.Perm (Fin 6) :=
  Equiv.swap (1 : Fin 6) 2 * Equiv.swap (2 : Fin 6) 4

-- Maps 0↦0, 1↦2, 2↦4, 3↦1, 4↦3, 5↦5
def σNeg33 : Equiv.Perm (Fin 6) :=
  Equiv.swap (1 : Fin 6) 2 * Equiv.swap (2 : Fin 6) 4 * Equiv.swap (3 : Fin 6) 4

def swap03 : Equiv.Perm (Fin 6) := Equiv.swap (0 : Fin 6) 3

lemma witness_rows_ok :
    (σNeg31 0 = 0 ∧ σNeg31 1 = 2 ∧ σNeg31 2 = 4 ∧ σNeg31 3 = 3 ∧ σNeg31 4 = 1 ∧ σNeg31 5 = 5) ∧
    (σNeg33 0 = 0 ∧ σNeg33 1 = 2 ∧ σNeg33 2 = 4 ∧ σNeg33 3 = 1 ∧ σNeg33 4 = 3 ∧ σNeg33 5 = 5) := by
  decide

set_option maxHeartbeats 2000000 in
theorem a369831_mid_swap_non_monotone :
    (∃ σ : Equiv.Perm (Fin 6), σ 0 < σ 3 ∧
      (OMA.S_oeis_a369831.toeplitz σ).permanent <
      (OMA.S_oeis_a369831.toeplitz (σ * swap03)).permanent) ∧
    (∃ σ : Equiv.Perm (Fin 6), σ 0 < σ 3 ∧
      (OMA.S_oeis_a369831.toeplitz (σ * swap03)).permanent <
      (OMA.S_oeis_a369831.toeplitz σ).permanent) := by
  constructor
  · refine ⟨σId, by decide, ?_⟩
    rw [permanent_eq_permRec, permanent_eq_permRec]
    decide +kernel
  · refine ⟨σNeg31, by decide, ?_⟩
    rw [permanent_eq_permRec, permanent_eq_permRec]
    decide +kernel

set_option maxHeartbeats 2000000 in
theorem a369833_mid_swap_non_monotone :
    (∃ σ : Equiv.Perm (Fin 6), σ 0 < σ 3 ∧
      (OMA.S_oeis_a369833.toeplitz σ).permanent <
      (OMA.S_oeis_a369833.toeplitz (σ * swap03)).permanent) ∧
    (∃ σ : Equiv.Perm (Fin 6), σ 0 < σ 3 ∧
      (OMA.S_oeis_a369833.toeplitz (σ * swap03)).permanent <
      (OMA.S_oeis_a369833.toeplitz σ).permanent) := by
  constructor
  · refine ⟨σId, by decide, ?_⟩
    rw [toeplitz33_eq_p6, toeplitz33_eq_p6, permanent_eq_permRec, permanent_eq_permRec]
    decide +kernel
  · refine ⟨σNeg33, by decide, ?_⟩
    rw [toeplitz33_eq_p6, toeplitz33_eq_p6, permanent_eq_permRec, permanent_eq_permRec]
    decide +kernel

end F04.Toeplitz

#print axioms F04.Toeplitz.a369831_mid_swap_non_monotone
#print axioms F04.Toeplitz.a369833_mid_swap_non_monotone
