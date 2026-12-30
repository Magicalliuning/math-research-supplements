import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Separating finitely many integral values in a modular polynomial fibre

After specialization at an integer m suppose the reduction modulo p
is a power of X - m. If an integral z is a root, then p divides the
value at m of its minimal polynomial. Consequently, on a fixed finite
set of possible z and outside finitely many primes, z must be m.
-/
open Polynomial
namespace SerreUniformity

theorem prime_dvd_nonunit_factor {R : Type*} [CommRing R] [IsDomain R] {x f : R}
    (hx : Prime x) (hf : ¬ IsUnit f) (n : ℕ) (h : f ∣ x ^ n) : x ∣ f := by
  induction n with
  | zero =>
    rw [pow_zero] at h
    exact (hf (isUnit_of_dvd_one h)).elim
  | succ n ih =>
    obtain ⟨u, hu⟩ := h
    rw [pow_succ'] at hu
    rcases hx.dvd_or_dvd (show x ∣ f * u from hu ▸ dvd_mul_right x (x ^ n)) with h | h
    · exact h
    obtain ⟨v, hv⟩ := h
    rw [hv, mul_left_comm f] at hu
    exact ih ⟨v, mul_left_cancel₀ hx.ne_zero hu⟩

theorem prime_dvd_minpoly_value {z : ℂ} (hz : IsIntegral ℤ z) (m : ℤ)
    {p : ℕ} (hp : p.Prime) (P : ℤ[X]) (hP : aeval z P = 0) (n : ℕ)
    (hred : P.map (Int.castRingHom (ZMod p)) = (X - C (m : ZMod p)) ^ n) :
    (p : ℤ) ∣ (minpoly ℤ z).eval m := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  let f := Int.castRingHom (ZMod p)
  let M := minpoly ℤ z
  have hdiv : M.map f ∣ (X - C (m : ZMod p)) ^ n := by
    obtain ⟨Q, hQ⟩ : M ∣ P := minpoly.isIntegrallyClosed_dvd hz hP
    rw [← hred, hQ, Polynomial.map_mul]
    exact dvd_mul_right _ _
  have hnu : ¬ IsUnit (M.map f) := by
    intro hu
    have h0 := natDegree_eq_zero_of_isUnit hu
    have hm : M.Monic := minpoly.monic hz
    rw [hm.natDegree_map] at h0
    exact (minpoly.natDegree_pos hz).ne' h0
  have hroot : (M.map f).eval (f m) = 0 :=
    dvd_iff_isRoot.mp (prime_dvd_nonunit_factor (prime_X_sub_C _) hnu n hdiv)
  rw [eval_map_apply] at hroot
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hroot

theorem integer_of_minpoly_root {z : ℂ} (hz : IsIntegral ℤ z)
    (m : ℤ) (hm : (minpoly ℤ z).eval m = 0) : z = (m : ℂ) := by
  have hdiv := (irreducible_X_sub_C m).dvd_symm (minpoly.irreducible hz)
    (dvd_iff_isRoot.mpr hm)
  obtain ⟨Q, hQ⟩ := hdiv
  have he := congrArg (aeval z : ℤ[X] →ₐ[ℤ] ℂ) hQ
  simpa [minpoly.aeval, sub_eq_zero] using he

theorem separate_finite_fiber (S : Finset ℂ) (m : ℤ) :
    ∃ B : ℕ, ∀ p : ℕ, p.Prime → B < p → ∀ z ∈ S, IsIntegral ℤ z →
      ∀ P : ℤ[X], aeval z P = 0 → ∀ n : ℕ,
        P.map (Int.castRingHom (ZMod p)) = (X - C (m : ZMod p)) ^ n → z = (m : ℂ) := by
  classical
  let size (z : ℂ) := ((minpoly ℤ z).eval m).natAbs
  refine ⟨S.sup size, ?_⟩
  intro p hp hlarge z hz hi P hP n hred
  have hd := prime_dvd_minpoly_value hi m hp P hP n hred
  apply integer_of_minpoly_root hi m
  by_contra hne
  have hle : p ≤ size z := by
    have hn := Int.natAbs_le_of_dvd_ne_zero hd hne
    simpa [size] using hn
  exact hlarge.not_ge (hle.trans (Finset.le_sup (f := size) hz))

#print axioms separate_finite_fiber
end SerreUniformity
