import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring

/-!
# Recovering the two factors of a Kronecker congruence

This is the algebraic step. Both graph identities are required in a
polynomial ring, rather than just at the finitely many rational points
of a finite field. The proof works over any integral domain.
-/
open Polynomial
open scoped Polynomial.Bivariate
namespace SerreUniformity

variable {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}

theorem branch_dvd {P : R[X][Y]}
    (hr : aevalAeval (X : R[X]) (X ^ n) P = 0) :
    (Y - C (X ^ n) : R[X][Y]) ∣ P := by
  have hh : (aevalAeval (X : R[X]) (X ^ n) : R[X][Y] →ₐ[R] R[X]).toRingHom =
      evalRingHom (X ^ n) := by ext <;> simp
  apply dvd_iff_isRoot.mpr
  change evalRingHom (X ^ n) P = 0
  rw [← hh]
  exact hr

theorem two_graphs {P : R[X][Y]} (hn : 1 < n) (hm : P.Monic)
    (hd : P.natDegree ≤ n + 1)
    (h₁ : aevalAeval (X : R[X]) (X ^ n) P = 0)
    (h₂ : aevalAeval ((X : R[X]) ^ n) X P = 0) :
    P = (Y - C (X ^ n)) * (Y ^ n - C X) := by
  have hn' : n ≠ 0 := by omega
  have h₃ : (X : R[X]) - (X ^ n) ^ n ≠ 0 := by
    intro he
    have he' := congrArg natDegree (sub_eq_zero.mp he)
    rw [natDegree_X, ← pow_mul, natDegree_X_pow] at he'
    exact (one_lt_mul_of_lt_of_le hn hn.le).ne he'
  obtain ⟨Q, hQ⟩ := branch_dvd h₁
  have hz : aevalAeval ((X : R[X]) ^ n) X Q = 0 := by
    rw [hQ, map_mul, map_sub, aevalAeval_Y, aevalAeval_C, map_pow, aeval_X] at h₂
    exact (mul_eq_zero.mp h₂).resolve_left h₃
  have hw : Y - C (X ^ n) ∣ Bivariate.swap Q := by
    apply branch_dvd
    rw [Bivariate.aevalAeval_swap, hz]
  have hdvd : Y ^ n - C X ∣ Q := by
    obtain ⟨T, hT⟩ := hw
    have h := congrArg Bivariate.swap hT
    rw [Bivariate.swap_swap_apply, map_mul, map_sub, Bivariate.swap_Y,
      map_pow C, map_pow, Bivariate.swap_X] at h
    refine ⟨-Bivariate.swap T, ?_⟩
    rw [h]
    ring
  have hfirst : (Y - C (X ^ n) : R[X][Y]).Monic := monic_X_sub_C _
  have hsecond : (Y ^ n - C X : R[X][Y]).Monic := monic_X_pow_sub_C _ hn'
  refine eq_of_monic_of_dvd_of_natDegree_le (hfirst.mul hsecond) hm ?_ ?_
  · rw [hQ]
    exact mul_dvd_mul_left _ hdvd
  · rw [natDegree_mul hfirst.ne_zero hsecond.ne_zero, natDegree_X_sub_C,
      natDegree_X_pow_sub_C, add_comm]
    exact hd

theorem graph_root {P : R[X][Y]} (hn : 1 < n) (hm : P.Monic)
    (hd : P.natDegree ≤ n + 1)
    (h₁ : aevalAeval (X : R[X]) (X ^ n) P = 0)
    (h₂ : aevalAeval ((X : R[X]) ^ n) X P = 0)
    {K : Type*} [CommRing K] [IsDomain K] [Algebra R K] {x y : K}
    (hxy : aevalAeval x y P = 0) :
    y = x ^ n ∨ y ^ n = x := by
  rw [two_graphs hn hm hd h₁ h₂, map_mul, map_sub, map_sub, aevalAeval_Y, aevalAeval_C,
    map_pow, aeval_X, map_pow, aevalAeval_Y, aevalAeval_X, mul_eq_zero,
    sub_eq_zero, sub_eq_zero] at hxy
  exact hxy

#print axioms graph_root
end SerreUniformity
