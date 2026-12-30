import Mathlib

/-! Algebraic contact terms for finite local refresh dynamics.
The support filtration is abstract. The Gibbs, heat and limit arguments
in the accompanying note are not postulated in this file. -/

noncomputable section
open Finset
open scoped RealInnerProductSpace
namespace LocalRefresh

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [Fintype I] (D : I → E →ₗ[ℝ] E) (b : I → ℝ)

def H : E →ₗ[ℝ] E := ∑ i, (b i) • (D i)

-- V j is the subspace supported in the j-th enlarged patch.
theorem propagate (V : ℕ → Submodule ℝ E)
    (step : ∀ j i, ∀ u ∈ V j, D i u ∈ V (j+1))
    {f : E} (hf : f ∈ V 0) (k : ℕ) : ((H D b)^[k]) f ∈ V k := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [H, LinearMap.sum_apply, LinearMap.smul_apply]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (step k i _ ih))

-- For every update either the source is unchanged, or the exterior test is.
theorem exterior (V : ℕ → Submodule ℝ E)
    (step : ∀ j i, ∀ u ∈ V j, D i u ∈ V (j+1))
    (symm : ∀ i (u v : E), ⟪D i u,v⟫ = ⟪u,D i v⟫)
    {f g : E} (hf : f ∈ V 0) (k : ℕ)
    (sep : ∀ i, (∀ u ∈ V k, D i u = 0) ∨ D i g = 0) :
    ⟪((H D b)^[k+1]) f,g⟫ = 0 := by
  have hm := propagate D b V step hf k
  rw [Function.iterate_succ_apply']
  simp only [H, LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, real_inner_smul_left]
  apply Finset.sum_eq_zero
  intro i _
  rcases sep i with hi|hi
  · unfold H at hm
    rw [hi _ hm,inner_zero_left,mul_zero]
  · rw [symm,hi,inner_zero_right,mul_zero]

def adjust (a : ℕ → ℝ) (N : ℕ) (f : E) :=
  f + ∑ k ∈ range N, a k • ((H D b)^[k+1]) f

theorem preserve (V : ℕ → Submodule ℝ E)
    (step : ∀ j i, ∀ u ∈ V j, D i u ∈ V (j+1))
    (symm : ∀ i (u v : E), ⟪D i u,v⟫ = ⟪u,D i v⟫)
    {f g : E} (hf : f ∈ V 0) (a : ℕ → ℝ) (N : ℕ)
    (sep : ∀ k < N, ∀ i, (∀ u ∈ V k, D i u = 0) ∨ D i g = 0) :
    ⟪adjust D b a N f,g⟫ = ⟪f,g⟫ := by
  rw [adjust,inner_add_left,sum_inner]
  suffices h : (∑ k ∈ range N, ⟪a k • ((H D b)^[k+1]) f,g⟫) = 0 by rw [h,add_zero]
  apply Finset.sum_eq_zero
  intro k hk
  rw [real_inner_smul_left,exterior D b V step symm hf k (sep k (mem_range.mp hk)),mul_zero]

-- The cost of the extra distance allocated to one time interval.
theorem absorb {z l s v : ℝ} (hz : 0 ≤ z) (hl : 0 ≤ l)
    (hs : 0 < s) (hv : 0 < v) :
    l - (z + Real.sqrt (4*v*s*l))^2 / (4*v*s) ≤ -z^2 / (4*v*s) := by
  have hd : 0 < 4*v*s := by positivity
  have hq : (Real.sqrt (4*v*s*l))^2 = 4*v*s*l := Real.sq_sqrt (by positivity)
  have hm : 0 ≤ z * Real.sqrt (4*v*s*l) := by positivity
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hd]
  nlinarith

end LocalRefresh
#print axioms LocalRefresh.propagate
#print axioms LocalRefresh.exterior
#print axioms LocalRefresh.preserve
#print axioms LocalRefresh.absorb
