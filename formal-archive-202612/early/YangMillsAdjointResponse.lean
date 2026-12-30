import Mathlib.Tactic

/-! The exact tangent map forced by common-frame covariance and transitivity
of the six staples. The Fourier multiplier concerns a conditional update. -/
namespace YangMillsAdjointResponse
open scoped BigOperators
noncomputable section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- One sixth per staple for any differentiable equivariant link center
whose derivative is invariant under the transitive stabilizer at flatness. -/
theorem average_derivative (L : (Fin 6 → E) →ₗ[ℝ] E)
    (equal : ∀ i j : Fin 6, ∀ x : E, L (Pi.single i x) = L (Pi.single j x))
    (common : ∀ x, L (fun _ => x) = x) (v : Fin 6 → E) :
    L v = (6:ℝ)⁻¹ • (∑ i, v i) := by
  classical
  have parts (w : Fin 6 → E) : (∑ i : Fin 6, Pi.single i (w i)) = w := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  have one_entry (x : E) : L (Pi.single (0:Fin 6) x) = (6:ℝ)⁻¹ • x := by
    have common_eq := common x
    rw [← parts (fun _ => x),map_sum] at common_eq
    simp_rw [fun i => equal i 0 x] at common_eq
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin] at common_eq
    calc
      _ = (6:ℝ)⁻¹ • ((6:ℝ) • L (Pi.single (0:Fin 6) x)) := by rw [smul_smul]; norm_num
      _ = (6:ℝ)⁻¹ • x := by
        have he : (6:ℝ) • L (Pi.single (0:Fin 6) x) = x := by
          exact (Nat.cast_smul_eq_nsmul ℝ 6 _).trans common_eq
        rw [he]
  calc
    _ = ∑ i, L (Pi.single i (v i)) := by rw [← map_sum,parts]
    _ = ∑ i, (6:ℝ)⁻¹ • v i := Finset.sum_congr rfl fun i _ => (equal i 0 (v i)).trans (one_entry _)
    _ = _ := (Finset.smul_sum ..).symm

def factor (k : ℝ) := (4+2*Real.cos k)/6

theorem transverse_wave (k x : ℝ) : (4*Real.cos x + Real.cos (x+k) +
    Real.cos (x-k))/6 = factor k * Real.cos x := by
  rw [Real.cos_add,Real.cos_sub]; unfold factor; ring

theorem deficit (k : ℝ) : 1-factor k = (2/3:ℝ)*Real.sin (k/2)^2 := by
  have e := Real.cos_two_mul (k/2)
  rw [show 2*(k/2)=k by ring] at e
  have h := Real.sin_sq_add_cos_sq (k/2)
  unfold factor; linarith

theorem long_wave : Filter.Tendsto factor (nhds 0) (nhds 1) := by
  have hc : Continuous factor := by unfold factor; fun_prop
  have eqn : factor 0 = 1 := by norm_num [factor]
  rw [← eqn]
  exact hc.continuousAt
end
end YangMillsAdjointResponse
