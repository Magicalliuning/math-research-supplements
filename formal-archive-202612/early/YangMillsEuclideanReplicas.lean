import Mathlib

namespace YangMillsEuclideanReplicas
open Finset MeasureTheory
open scoped BigOperators
noncomputable section

/-- Summing return probabilities in identical momentum bins keeps the
square of the total single-word band weight divided by the bin count. -/
theorem bin_collision {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i)^2 ≤ (s.card:ℝ) * ∑ i ∈ s, (a i)^2 := by
  simpa using (Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) a)

/-- For phases within half a radian of the origin the normalized
Fejer kernel is bounded below, independently of the number of samples. -/
theorem coherent_bin (n : ℕ) (hn : 0<n) (z : ℕ → ℂ)
    (hz : ∀ j<n, 1/2 ≤ (z j).re) :
    (1/4:ℝ) ≤ Complex.normSq (∑ j ∈ range n, z j)/(n:ℝ)^2 := by
  have h := Finset.sum_le_sum (s:=range n) (f:=fun _ => (1/2:ℝ)) (g:=fun j => (z j).re)
    (fun j hj => hz j (Finset.mem_range.mp hj))
  have s : (n:ℝ)/2 ≤ (∑ j ∈ range n, z j).re := by simpa [Complex.re_sum,div_eq_mul_inv] using h
  rw [le_div_iff₀ (by positivity),Complex.normSq_apply]
  have hs := sq_le_sq₀ (by positivity : 0≤(n:ℝ)/2) ((by positivity : (0:ℝ)≤(n:ℝ)/2).trans s)
  nlinarith only [hs.mpr s,sq_nonneg (∑ j ∈ range n, z j).im]

/-- Bound for the absolute coefficient cost of the finite positive-time
Bernstein filter after it is expanded in heat powers. -/
theorem bernstein_cost (d : ℕ) (mask : ℕ → ℝ) (hm : ∀ j, mask j≤1) :
    (∑ j ∈ range (d+1), mask j*(d.choose j:ℝ)*2^(d-j)) ≤ 3^d := by
  have h := Finset.sum_le_sum (s:=range (d+1)) (f:=fun j => mask j*(d.choose j:ℝ)*2^(d-j))
    (g:=fun j => (1:ℝ)^j*2^(d-j)*(d.choose j:ℝ)) (fun j _ => by
      simp only [one_pow,one_mul]
      calc mask j*(d.choose j:ℝ)*2^(d-j) ≤ 1*(d.choose j:ℝ)*2^(d-j) := by gcongr; exact hm j
           _ = _ := by ring)
  refine h.trans_eq ?_
  rw [←add_pow]
  norm_num

/-- The positive-energy difference removes the vacuum and the factor
1/E in the thermal mass-shell density simultaneously. -/
theorem damped_shell {E τ : ℝ} (hE : 0<E) (hτ : 0≤τ) :
    0 ≤ (1-Real.exp (-τ*E))/(2*E) ∧ (1-Real.exp (-τ*E))/(2*E) ≤ τ/2 := by
  constructor
  · apply div_nonneg _ (by positivity)
    apply sub_nonneg.mpr (Real.exp_le_one_iff.mpr _)
    nlinarith only [mul_nonneg hτ hE.le]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith only [Real.add_one_le_exp (-τ*E)]
def binTerm (d j : ℕ) (x : ℝ) := x^j*(1-x)^(d-j)*(d.choose j:ℝ)

/-- The exponential moment of the binomial mask is a single explicit power. -/
theorem tilted_sum (d : ℕ) (x : ℝ) :
    (∑ j ∈ range (d+1), (3:ℝ)^j*binTerm d j x) = (1+2*x)^d := by
  rw [show 1+2*x=3*x+(1-x) by ring,add_pow]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_pow]
  unfold binTerm
  ring

/-- A common gap at least M makes the two-packet heat multiplier
at most 1/4. Even after the inverse spatial bin volume is applied,
the finite temporal filter then has a geometrically vanishing tail. -/
theorem scaled_tail (n : ℕ) (s : Finset ℕ) (hs : s ⊆ range (16*n+1))
    (lo : ∀ j ∈ s, 8*n ≤ j) {x : ℝ} (hx : 0≤x) (hu : x≤1/4) :
    8^n*(∑ j ∈ s, binTerm (16*n) j x) ≤ (6561/8192:ℝ)^n := by
  have pos (j : ℕ) : 0 ≤ binTerm (16*n) j x := by
    unfold binTerm
    have : 0≤1-x := by linarith
    positivity
  have first : (3:ℝ)^(8*n)*(∑ j ∈ s, binTerm (16*n) j x) ≤ (1+2*x)^(16*n) := by
    rw [← tilted_sum,Finset.mul_sum]
    apply (Finset.sum_le_sum (s:=s) (g:=fun j => (3:ℝ)^j*binTerm (16*n) j x)
      (fun j hj => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (lo j hj)) (pos j))).trans
    exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => mul_nonneg (by positivity) (pos j))
  have h := first.trans (pow_le_pow_left₀ (by linarith : 0≤1+2*x) (by linarith : 1+2*x≤3/2) (16*n))
  have bound : (∑ j ∈ s, binTerm (16*n) j x) ≤ (3/2:ℝ)^(16*n)/3^(8*n) :=
    (le_div_iff₀ (by positivity)).mpr (by simpa [mul_comm] using h)
  apply (mul_le_mul_of_nonneg_left bound (by positivity : 0≤(8:ℝ)^n)).trans_eq
  rw [pow_mul,pow_mul,←div_pow,←mul_pow]
  norm_num

theorem coefficient_resolution (n : ℕ) : (3:ℝ)^(16*n) ≤ ((2:ℝ)^n)^26 := by
  calc (3:ℝ)^(16*n) = ((3:ℝ)^16)^n := pow_mul _ _ _
       _ ≤ ((2:ℝ)^26)^n := pow_le_pow_left₀ (by positivity) (by norm_num) n
       _ = ((2:ℝ)^n)^26 := by rw [←pow_mul,←pow_mul,Nat.mul_comm 26 n]


end
end YangMillsEuclideanReplicas
