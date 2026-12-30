import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.NumberTheory.ModularForms.LevelOne.Basic
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Transferring polynomial equations through a common integral q-expansion

An integer power series is allowed to represent a function after multiplication
by a nonnegative power of q. Equalities of functions then survive any ring
homomorphism on the integral series for which q has nonzero image.
-/

open UpperHalfPlane Polynomial ModularForm
open Function.Periodic (qParam)
open scoped MatrixGroups Polynomial.Bivariate

namespace SerreUniformity

def Represents {K : Type} [Field K] (φ : PowerSeries ℤ →+* K)
    (f : ℍ → ℂ) (x : K) : Prop :=
  ∃ (n : ℕ) (A : PowerSeries ℤ),
    (∀ z : ℍ, HasSum (fun i : ℕ => (A.coeff i : ℂ) * qParam 1 z ^ i)
      (qParam 1 z ^ n * f z)) ∧ φ A = φ PowerSeries.X ^ n * x

namespace Represents
variable {K : Type} [Field K] {φ : PowerSeries ℤ →+* K}
variable {f g : ℍ → ℂ} {x y : K}

private theorem cauchy {A B : PowerSeries ℤ} {q a b : ℂ}
    (ha : HasSum (fun i : ℕ => (A.coeff i : ℂ) * q ^ i) a)
    (hb : HasSum (fun i : ℕ => (B.coeff i : ℂ) * q ^ i) b) :
    HasSum (fun i : ℕ => ((A * B).coeff i : ℂ) * q ^ i) (a * b) := by
  have hs := (summable_norm_sum_mul_antidiagonal_of_summable_norm
    ha.summable.norm hb.summable.norm).of_norm.hasSum
  have e := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    ha.summable.norm hb.summable.norm
  rw [ha.tsum_eq, hb.tsum_eq] at e
  rw [e]
  refine hs.congr_fun fun n => ?_
  rw [PowerSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  rw [← Finset.mem_antidiagonal.mp hij, pow_add]
  push_cast
  ring

private theorem shift (m : ℕ) (q : ℂ) :
    HasSum (fun i : ℕ => ((PowerSeries.X ^ m : PowerSeries ℤ).coeff i : ℂ) * q ^ i) (q ^ m) := by
  refine (hasSum_ite_eq m (q ^ m)).congr_fun fun i => ?_
  by_cases h : i = m <;> simp [PowerSeries.coeff_X_pow, h]

theorem integer (n : ℤ) : Represents φ (fun _ => (n : ℂ)) (n : K) := by
  refine ⟨0, PowerSeries.C n, ?_, ?_⟩
  · intro z
    rw [pow_zero, one_mul]
    refine (hasSum_ite_eq 0 (n : ℂ)).congr_fun fun i => ?_
    rw [PowerSeries.coeff_C]
    by_cases h : i = 0 <;> simp [h]
  · simp

theorem add (hf : Represents φ f x) (hg : Represents φ g y) :
    Represents φ (fun z => f z + g z) (x + y) := by
  obtain ⟨n, A, ha, ea⟩ := hf
  obtain ⟨m, B, hb, eb⟩ := hg
  refine ⟨n + m, A * PowerSeries.X ^ m + B * PowerSeries.X ^ n, ?_, ?_⟩
  · intro z
    have h := (cauchy (ha z) (shift m _)).add (cauchy (hb z) (shift n _))
    rw [show qParam 1 z ^ (n + m) * (f z + g z) =
      qParam 1 z ^ n * f z * qParam 1 z ^ m +
      qParam 1 z ^ m * g z * qParam 1 z ^ n by rw [pow_add]; ring]
    simpa only [map_add, Int.cast_add, add_mul] using h
  · rw [map_add, map_mul, map_mul, map_pow, map_pow, ea, eb, pow_add]
    ring

theorem mul (hf : Represents φ f x) (hg : Represents φ g y) :
    Represents φ (fun z => f z * g z) (x * y) := by
  obtain ⟨n, A, ha, ea⟩ := hf
  obtain ⟨m, B, hb, eb⟩ := hg
  refine ⟨n + m, A * B, ?_, ?_⟩
  · intro z
    rw [pow_add, mul_mul_mul_comm]
    exact cauchy (ha z) (hb z)
  · rw [map_mul, ea, eb, pow_add]
    ring

theorem pow (hf : Represents φ f x) (n : ℕ) :
    Represents φ (fun z => f z ^ n) (x ^ n) := by
  induction n with
  | zero => simpa using (integer (φ := φ) 1)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem zero_of_vanish (hf : Represents φ f x) (hne : φ PowerSeries.X ≠ 0)
    (h : ∀ z, f z = 0) : x = 0 := by
  obtain ⟨n, A, ha, ea⟩ := hf
  have hz : A = 0 := by
    ext i
    have hc := ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL
      (f := (0 : ModularForm 𝒮ℒ 4)) (c := fun j => (A.coeff j : ℂ))
      (fun z => by simpa [h, smul_eq_mul] using ha z) i
    have : (A.coeff i : ℂ) = 0 := by simpa [UpperHalfPlane.qExpansion_zero] using hc
    rw [map_zero]
    exact_mod_cast this
  rw [hz, map_zero] at ea
  exact (mul_eq_zero.mp ea.symm).resolve_left (pow_ne_zero _ hne)

theorem polynomial (hf : Represents φ f x) (P : ℤ[X]) :
    Represents φ (fun z => aeval (f z) P) (aeval x P) := by
  induction P using Polynomial.induction_on' with
  | add _ _ h₁ h₂ => simpa only [map_add] using h₁.add h₂
  | monomial n a =>
    simpa [← C_mul_X_pow_eq_monomial] using (integer (φ := φ) a).mul (hf.pow n)

theorem bivariate (hf : Represents φ f x) (hg : Represents φ g y) (P : ℤ[X][Y]) :
    Represents φ (fun z => aevalAeval (f z) (g z) P) (aevalAeval x y P) := by
  induction P using Polynomial.induction_on' with
  | add _ _ h₁ h₂ => simpa only [map_add] using h₁.add h₂
  | monomial n a =>
    simp only [← C_mul_X_pow_eq_monomial, map_mul, aevalAeval_C, map_pow, aevalAeval_Y]
    exact (hf.polynomial a).mul (hg.pow n)

end Represents
#print axioms Represents.zero_of_vanish
#print axioms Represents.bivariate
end SerreUniformity
