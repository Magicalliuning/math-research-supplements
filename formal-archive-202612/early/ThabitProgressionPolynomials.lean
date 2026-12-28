import FormalConjectures.Wikipedia.ThabitNumber
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-! Irreducibility over the rationals of the three polynomials obtained by
putting `n = s*k + b + 1` and `X = 2^k` in the Thabit triple. -/

namespace ThabitProgressionPolynomials
open Polynomial AdjoinRoot

/-- Taking the rational norm of a root of an irreducible factor shows that its
degree is divisible by `m` if a linear combination of valuations takes value
one at the leading coefficient. -/
private theorem binomial {m : ℕ} (hm : 0 < m) {c : ℚ} (hc : c ≠ 0)
    (v : ℚ → ℤ) (hv : ∀ (z : ℚ) (k : ℕ), v (z^k) = (k:ℤ)*v z)
    (hcinv : v c⁻¹ = -1) : Irreducible (C c * X^m - 1) := by
  let f : ℚ[X] := X^m - C c⁻¹
  have hf : f ≠ 0 := X_pow_sub_C_ne_zero hm _
  have hdeg : f.natDegree = m := natDegree_X_pow_sub_C
  have hu : ¬ IsUnit f := by
    rw [isUnit_iff_degree_eq_zero]; simp [f, degree_X_pow_sub_C hm, hm.ne']
  obtain ⟨g, hg, hd⟩ := WfDvdMonoid.exists_irreducible_factor hu hf
  have root_eq := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ hd (AdjoinRoot.eval₂_root g)
  change eval₂ _ _ (X^m - C c⁻¹) = 0 at root_eq
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at root_eq
  let z := Algebra.norm ℚ (AdjoinRoot.root g)
  have hn : z^m = (c⁻¹)^g.natDegree := by
    change (Algebra.norm ℚ (AdjoinRoot.root g))^m = _
    rw [← map_pow, root_eq, ← AdjoinRoot.algebraMap_eq, Algebra.norm_algebraMap,
      (powerBasis hg.ne_zero).finrank, powerBasis_dim hg.ne_zero]
  have e := congrArg v hn
  rw [hv, hv, hcinv, mul_neg_one] at e
  have hz : (m : ℤ) ∣ (g.natDegree : ℤ) := ⟨-v z, by rw [mul_neg, e, neg_neg]⟩
  have hdiv : m ∣ g.natDegree := by exact_mod_cast hz
  have ge := Nat.le_of_dvd (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hg)) hdiv
  have hi := (associated_of_dvd_of_natDegree_le hd hf (hdeg.trans_le ge)).irreducible hg
  have hscale : C c * f = C c * X^m - 1 := by
    rw [show f = X^m-C c⁻¹ from rfl, mul_sub, ← map_mul, mul_inv_cancel₀ hc, map_one]
  rw [← hscale, irreducible_mul_iff]
  have unit : IsUnit (C c : ℚ[X]) := (isUnit_iff_ne_zero.mpr hc).map C
  tauto

private theorem v32 : padicValRat 3 2 = 0 := by decide +kernel

/-- The first two polynomials have 3-adic valuation one in their leading coefficient. -/
theorem first (s b : ℕ) (hs : 0 < s) : Irreducible (C (3*2^b : ℚ) * X^s - 1) := by
  apply binomial hs (by positivity) (padicValRat 3) (fun _ _ => padicValRat.pow _)
  rw [padicValRat.inv, padicValRat.mul (by norm_num) (by positivity), padicValRat.pow,
    v32, show padicValRat 3 3 = 1 from padicValRat.self (by decide)]
  ring

/-- For the third member the valuation difference `v₂ - b*v₃` takes value one. -/
theorem third (s b : ℕ) (hs : 0 < s) :
    Irreducible (C (9*2^(2*b+1) : ℚ) * X^(2*s) - 1) := by
  let v (x : ℚ) : ℤ := padicValRat 2 x - (b:ℤ)*padicValRat 3 x
  apply binomial (by omega) (by positivity) v
  · intro z k; simp only [v, padicValRat.pow]; ring
  · change padicValRat 2 _ - (b:ℤ)*padicValRat 3 _ = -1
    rw [padicValRat.inv, padicValRat.inv,
      padicValRat.mul (p:=2) (by norm_num) (by positivity),
      padicValRat.mul (p:=3) (by norm_num) (by positivity), padicValRat.pow, padicValRat.pow,
      v32, show padicValRat 2 2 = 1 from padicValRat.self (by decide),
      show padicValRat 3 9 = 2 by decide +kernel, show padicValRat 2 9 = 0 by decide +kernel]
    push_cast
    ring

/-- Every arithmetic progression of positive exponents has three irreducible member polynomials. -/
theorem on_progression (s b : ℕ) (hs : 0 < s) :
    Irreducible (C (3*2^b : ℚ)*X^s - 1) ∧
    Irreducible (C (3*2^(b+1) : ℚ)*X^s - 1) ∧
    Irreducible (C (9*2^(2*b+1) : ℚ)*X^(2*s) - 1) :=
  ⟨first s b hs, first s (b+1) hs, third s b hs⟩

/-- Substitution at powers of two recovers the three natural numbers in the upstream question. -/
theorem values_on_progression (s b k : ℕ) :
    let n := s*k+b+1
    (C (3*2^b : ℚ)*X^s - 1).eval (2^k) = (ThabitNumber.thabitNumber (n-1) : ℚ) ∧
    (C (3*2^(b+1) : ℚ)*X^s - 1).eval (2^k) = (ThabitNumber.thabitNumber n : ℚ) ∧
    (C (9*2^(2*b+1) : ℚ)*X^(2*s) - 1).eval (2^k) = ((9*2^(2*n-1)-1 : ℕ) : ℚ) := by
  dsimp only
  simp only [ThabitNumber.thabitNumber, Nat.add_sub_cancel, eval_sub, eval_mul, eval_C,
    eval_pow, eval_X, eval_one]
  have last : 2*(s*k+b+1)-1 = (2*s)*k+(2*b+1) := by rw [Nat.mul_assoc 2 s k]; omega
  rw [last]
  simp only [Nat.cast_sub (by exact Nat.succ_le_of_lt (by positivity) : 1 ≤ 3*2^(s*k+b)),
    Nat.cast_sub (by exact Nat.succ_le_of_lt (by positivity) : 1 ≤ 3*2^(s*k+b+1)),
    Nat.cast_sub (by exact Nat.succ_le_of_lt (by positivity) : 1 ≤ 9*2^((2*s)*k+(2*b+1))),
    Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
  simp only [← pow_mul]
  rw [Nat.mul_comm k s, Nat.mul_comm k (2*s)]
  simp only [pow_add]
  exact ⟨by ring, by ring, by ring⟩

#print axioms values_on_progression
#print axioms on_progression
end ThabitProgressionPolynomials
