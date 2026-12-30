import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Lemmas

open Polynomial

namespace Recycled

-- The two Taylor kernels after cancelling the common positive factors.
theorem kernelCompare (d m j : ℕ) (hm : 2 ≤ m) (hd : m+2 ≤ d) (hj : j < m) :
    (d-2-j).choose (m-1-j) ≤ m * (d-3-j).choose (m-1-j) ∧
    (0 < j → (d-2-j).choose (m-1-j) < m * (d-3-j).choose (m-1-j)) := by
  let N := d - 3 - j
  let K := m - 1 - j
  have hn : N + 1 = d - 2 - j := by unfold N; omega
  have hk : K ≤ N := by unfold N K; omega
  have hdiff : N + 1 - K = d - m - 1 := by unfold N K; omega
  have hp : 0 < d - m - 1 := by omega
  have hpos : 0 < N.choose K := Nat.choose_pos hk
  have hrel := Nat.choose_mul_succ_eq N K
  rw [hdiff] at hrel
  have hgap : m * (d-m-1) = N + 1 + ((m-1)*(d-m-2)+j) := by
    have he : d-m-1 = (d-m-2)+1 := by omega
    have hb : m = m-1+1 := by omega
    have hc : N+1+j = d-m-2 + m := by unfold N; omega
    rw [he, Nat.mul_add, Nat.mul_one]
    have hg : m * (d-m-2) = (m-1)*(d-m-2)+(d-m-2) := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, ← hb]
    omega
  rw [← hn]
  change (N+1).choose K ≤ m * N.choose K ∧
    (0 < j → (N+1).choose K < m * N.choose K)
  have heq : m * N.choose K * (d-m-1) = N.choose K * (N+1+((m-1)*(d-m-2)+j)) := by
    rw [← hgap]; ac_rfl
  constructor
  · apply Nat.le_of_mul_le_mul_right _ hp
    rw [heq, ← hrel]
    exact Nat.mul_le_mul_left _ (by omega)
  · intro hjp
    apply Nat.lt_of_mul_lt_mul_right
    rw [heq, ← hrel]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hpos

theorem endpoints (a b c d m : ℚ) (ha : a ≠ 0) (hd : d ≠ 0)
    (hr : b = 0 ∨ d / b < 1 / m) (hl : b = 0 ∨ 1 / m < c / a) :
    d * a - b * c ≠ 0 := by
  by_cases hb : b = 0
  · simpa [hb] using mul_ne_zero hd ha
  intro h
  have he : d / b = c / a :=
    (div_eq_div_iff hb ha).mpr (by rw [mul_comm c b]; exact sub_eq_zero.mp h)
  exact (ne_of_lt (lt_trans (hr.resolve_left hb) (hl.resolve_left hb))) he

variable {K : Type*} [Field K] [Algebra ℚ K]

theorem degreeDrop (z : K) (D : ℕ) (U F : ℚ[X])
    (hu : U.natDegree ≤ D) (hf : F.natDegree ≤ D)
    (hdet : F.coeff D * U.coeff 0 - U.coeff D * F.coeff 0 ≠ 0)
    (huz : aeval z U = 0) (hfz : aeval z F = 0) :
    IsAlgebraic ℚ z ∧ (minpoly ℚ z).natDegree < D := by
  let Q := C (F.coeff D) * U - C (U.coeff D) * F
  have hQ : Q ≠ 0 := by
    intro he
    apply hdet
    simpa [Q, coeff_C_mul] using congrArg (fun P : ℚ[X] => P.coeff 0) he
  have hz : aeval z Q = 0 := by simp [Q, huz, hfz]
  have hbound : Q.natDegree ≤ D :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ U).trans hu)
      ((natDegree_C_mul_le _ F).trans hf))
  have hlt : Q.natDegree < D := by
    apply lt_of_le_of_ne hbound
    intro he
    have hcoeff : Q.coeff D = 0 := by simp [Q, mul_comm]
    rw [← he, coeff_natDegree] at hcoeff
    exact (leadingCoeff_ne_zero.mpr hQ) hcoeff
  exact ⟨⟨Q, hQ, hz⟩, lt_of_le_of_lt
    (natDegree_le_of_dvd (minpoly.dvd ℚ z hz) hQ) hlt⟩

theorem valuationBalance (q m : ℕ) (δ : ℚ) (he : ((q - m : ℕ) : ℚ)*δ = 1)
    (e : ℕ) (he1 : (1 : ℚ) ≤ e*δ) : q - m ≤ e := by
  have hp : 0 < δ := by
    by_contra! hn
    have hv := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℚ) (q-m)) hn
    linarith
  have hh : ((q - m : ℕ) : ℚ) ≤ (e : ℚ) :=
    le_of_mul_le_mul_right (he.le.trans he1) hp
  exact_mod_cast hh

-- Here U and F have already been constructed, and the p-adic input is explicit.
theorem noLift (z : K) (q m e : ℕ) (U F : ℚ[X]) (δ : ℚ)
    (hu : U.natDegree ≤ q-m) (hf : F.natDegree ≤ q-m)
    (ha : U.coeff 0 ≠ 0) (hd : F.coeff (q-m) ≠ 0)
    (hr : U.coeff (q-m) = 0 ∨ F.coeff (q-m) / U.coeff (q-m) < 1 / (m : ℚ))
    (hl : U.coeff (q-m) = 0 ∨ 1 / (m : ℚ) < F.coeff 0 / U.coeff 0)
    (he : ((q-m : ℕ) : ℚ) * δ = 1) (he1 : (1 : ℚ) ≤ e*δ)
    (he2 : e ≤ (minpoly ℚ z).natDegree) :
    ¬ (aeval z U = 0 ∧ aeval z F = 0) := by
  rintro ⟨huz, hfz⟩
  have hdet := endpoints _ _ _ _ _ ha hd hr hl
  have hlt := (degreeDrop z (q-m) U F hu hf hdet huz hfz).2
  exact (not_le.mpr hlt) ((valuationBalance q m δ he e he1).trans he2)

end Recycled

#print axioms Recycled.kernelCompare
#print axioms Recycled.endpoints
#print axioms Recycled.degreeDrop
#print axioms Recycled.valuationBalance
#print axioms Recycled.noLift
