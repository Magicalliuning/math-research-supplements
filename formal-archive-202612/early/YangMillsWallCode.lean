import Mathlib

namespace YangMillsWallCode
open Finset

/-- For a finite prediction cell the conditional mean minimizes the squared
error. No positive lower bound on the mass of any cell is implicit. -/
theorem cell_variance {ι : Type*} (s : Finset ι) (p f : ι → ℝ) (a v : ℝ)
    (avg : ∑ i∈s, p i*(f i-v)=0) :
    ∑ i∈s, p i*(f i-a)^2 =
      ∑ i∈s, p i*(f i-v)^2 + (∑ i∈s, p i)*(v-a)^2 := by
  calc
    _ = ∑ i∈s, ((p i*(f i-v)^2 + p i*(f i-v)*(2*(v-a))) + p i*(v-a)^2) := by
      apply sum_congr rfl; intro i _; ring
    _ = _ := by rw [sum_add_distrib,sum_add_distrib,←sum_mul,avg,zero_mul,add_zero,←sum_mul]

/-- Oscillation bounds the loss of scalar prediction in each cell. -/
theorem cell_loss {ι : Type*} (s : Finset ι) (p f : ι → ℝ) (v d : ℝ)
    (pos : ∀ i∈s, 0≤p i) (osc : ∀ i∈s, |f i-v|≤d) :
    ∑ i∈s, p i*(f i-v)^2 ≤ (∑ i∈s, p i)*d^2 := by
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  have step := pow_le_pow_left₀ (abs_nonneg (f i-v)) (osc i hi) 2
  rw [sq_abs] at step
  exact mul_le_mul_of_nonneg_left step (pos i hi)

/-- Two choices of vertex representatives differ by a vertex sign, which
cancels around a face. Multiplicative version for an arbitrary abelian group. -/
theorem face_bits {G : Type*} [CommGroup G] (a b c d s t u v : G) :
    (s*a/t)*(t*b/u)*(u*c/v)*(v*d/s)=a*b*c*d := by simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

/-- Numerators and denominators of normalized positive Gibbs integrals
each cost at most one factor exp(k) under a bounded action perturbation. -/
theorem likelihood_ratio {p p' Z Z' k : ℝ} (hz : 0<Z) (hz' : 0<Z')
    (hpp : p'≤Real.exp k*p) (hp : 0≤p) (hzz : Z≤Real.exp k*Z') :
    p'/Z' ≤ Real.exp (2*k)*(p/Z) := by
  rw [show (2:ℝ)*k=k+k by ring,Real.exp_add]
  rw [div_le_iff₀ hz']
  rw [←mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hz]
  nlinarith [mul_le_mul_of_nonneg_right hpp hz.le,
    mul_le_mul_of_nonneg_left hzz (mul_nonneg (Real.exp_pos k).le hp)]

end YangMillsWallCode
