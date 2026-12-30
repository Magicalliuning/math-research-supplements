import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Module
namespace Packing
variable {U : Type} [AddCommGroup U] [Module ℝ U]
abbrev E := Fin 3 → ℝ

theorem dimension {k : ℕ} (A : U →ₗ[ℝ] E) (B : U →ₗ[ℝ] (Fin k → ℝ))
    (h : ∀ x, A x = 0 → B x = 0 → x = 0) : finrank ℝ U ≤ 3+k := by
  have hi : Function.Injective (A.prod B) := by
    intro x y e
    have h1 : A x = A y := congrArg Prod.fst e
    have h2 : B x = B y := congrArg Prod.snd e
    exact sub_eq_zero.mp (h (x-y) (by rw [map_sub, h1, sub_self])
      (by rw [map_sub, h2, sub_self]))
  simpa [E,finrank_prod,finrank_pi] using LinearMap.finrank_le_finrank_of_injective hi

theorem regroup {ι κ : Type} [Fintype ι] [Fintype κ]
    (c : ι → ℝ) (h : ι → κ → ℝ) (w : κ → E) :
    (∑ t, c t • ∑ j, h t j • w j) = ∑ j, (∑ t, c t * h t j) • w j := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_smul]

theorem no_change {ι : Type} [Fintype ι]
    (A : E) (b : ι → ℝ) (w : ι → E) (s : ℝ)
    (ha : A = 0) (hb : ∀ j, b j = 0) :
    s • A + s^2 • (∑ j, b j • w j) = 0 := by simp [ha,hb]

theorem shared (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x p v w : E) (s : ℝ)
    (h : B x (p-x) = 0) (ht : B v (p-x) + B x (w-v) = 0)
    (hq : B v (w-v) = 0) :
    B (x+s • v) ((p+s • w)-(x+s • v)) = 0 := by
  rw [show p+s • w-(x+s • v) = (p-x)+s • (w-v) by rw [smul_sub]; abel]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h, hq]
  linarith [congrArg (fun a : ℝ => s*a) ht]

theorem budget (k r d : ℕ) (hd : 3*k ≤ d+r) (hm : d ≤ 3+k) :
    2*k ≤ 3+r := by omega

#print axioms dimension
#print axioms regroup
#print axioms no_change
#print axioms shared
#print axioms budget
end Packing
