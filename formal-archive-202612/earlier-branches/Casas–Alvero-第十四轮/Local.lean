import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Eval.Coeff

open Polynomial
namespace CACluster

variable {A K : Type*} [CommRing A] [Field K]

theorem mapRow (f : A →+* K) (P : A[X]) (i : ℕ) :
    (hasseDeriv i P).map f = hasseDeriv i (P.map f) := by
  ext n
  simp only [coeff_map, hasseDeriv_coeff, map_mul, map_natCast]

theorem evalRow (f : A →+* K) (P : A[X]) (i : ℕ) (x : A) :
    (hasseDeriv i (P.map f)).eval (f x) = f ((hasseDeriv i P).eval x) := by
  rw [← mapRow, eval_map_apply]

theorem outside (f : A →+* K) (P : A[X]) (d : ℕ)
    (degree : (P.map f).natDegree = d) (nonzero : P.map f ≠ 0) (x : A) :
    (hasseDeriv d P).eval x ≠ 0 := by
  intro h
  have e := evalRow f P d x
  rw [h, map_zero, ← degree, hasseDeriv_natDegree_eq_C, eval_C] at e
  exact (leadingCoeff_ne_zero.mpr nonzero) e

theorem rowAtZero (Q : K[X]) (i : ℕ) :
    (hasseDeriv i Q).eval 0 = Q.coeff i := by
  rw [← coeff_zero_eq_eval_zero, hasseDeriv_coeff]
  simp

theorem descend (f : A →+* K) (P : A[X]) (h d : ℕ)
    (pos : 0 < h)
    (low : ∀ i < h, (P.map f).coeff i = 0)
    (rows : ∀ i, h ≤ i → i < d → ∃ x : A, P.eval x = 0 ∧
      (hasseDeriv i P).eval x = 0) :
    ∀ i, 0 < i → i < d → ∃ z : K, (P.map f).eval z = 0 ∧
      (hasseDeriv i (P.map f)).eval z = 0 := by
  intro i _ hi
  by_cases l : i < h
  · exact ⟨0, by rw [← coeff_zero_eq_eval_zero, low 0 pos], by rw [rowAtZero, low i l]⟩
  · obtain ⟨x,hx,hy⟩ := rows i (le_of_not_gt l) hi
    exact ⟨f x, by rw [eval_map_apply,hx,map_zero], by rw [evalRow,hy,map_zero]⟩

theorem boundary (f : A →+* K) (P : A[X]) (h : ℕ)
    (nz : (P.map f).coeff h ≠ 0) (x : A)
    (hx : (hasseDeriv h P).eval x = 0) : f x ≠ 0 := by
  intro hz
  have e := evalRow f P h x
  rw [hx, map_zero, hz, rowAtZero] at e
  exact nz e

theorem pin (d e H : ℕ) (bounds : H ≤ d ∧ d ≤ e)
    (esc : ∀ i, H ≤ i → i < e → i ≠ d) : d=e := by
  exact bounds.2.eq_or_lt.resolve_right (fun lt => esc d bounds.1 lt rfl)

theorem powers (z : K) : (z^12)^5 = (z^10)^6 := by
  rw [← pow_mul, ← pow_mul]

theorem incompatible :
    (6^5 : ℕ) % 59 = 47 ∧ (38^6 : ℕ) % 59 = 4 := by decide

#print axioms mapRow
#print axioms evalRow
#print axioms outside
#print axioms rowAtZero
#print axioms descend
#print axioms boundary
#print axioms pin
#print axioms powers
#print axioms incompatible
end CACluster
