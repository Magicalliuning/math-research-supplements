import Mathlib

namespace YangMillsPhysicalWindowBound
open MeasureTheory Set
noncomputable section

/-- Centered transfer spectral weight in the requested open physical
band is bounded by one earlier positive-time correlation. -/
theorem low_energy_mass (ν : Measure ℝ) [IsFiniteMeasure ν] {n u : ℝ}
    (hn : 0 ≤ n) (heat : Integrable (fun e : ℝ => Real.exp (-(n*e))) ν) :
    ν.real (Ioo 0 u) ≤ Real.exp (n*u)*∫ e, Real.exp (-(n*e)) ∂ν := by
  let B := Ioo (0:ℝ) u
  have h : ∀ e ∈ B, Real.exp (-(n*u)) ≤ Real.exp (-(n*e)) := by
    intro e he
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left he.2.le hn))
  have integ := setIntegral_mono_on (μ:=ν) (s:=B) (integrable_const (Real.exp (-(n*u)))).integrableOn
    heat.integrableOn measurableSet_Ioo h
  have all : (∫ e in B, Real.exp (-(n*e)) ∂ν) ≤ ∫ e, Real.exp (-(n*e)) ∂ν :=
    integral_mono_measure Measure.restrict_le_self (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le) heat
  have bound := integ.trans all
  rw [setIntegral_const,smul_eq_mul,Real.exp_neg,←div_eq_mul_inv] at bound
  simpa only [mul_comm] using (div_le_iff₀ (Real.exp_pos _)).mp bound

/-- In a real positive thermal trace each symmetric pair decreases
until half the circumference. The center word is allowed to have
nonzero weight on several eigenspaces. -/
theorem paired_heat {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (n k : ℕ) :
    a^(n+1)*b^(n+k+1)+b^(n+1)*a^(n+k+1) ≤
      a^n*b^(n+k+2)+b^n*a^(n+k+2) := by
  have h := mul_nonneg (sub_nonneg.mpr hab)
    (sub_nonneg.mpr (pow_le_pow_left₀ ha hab (k+1)))
  have v := mul_nonneg (mul_nonneg (pow_nonneg ha n) (pow_nonneg (ha.trans hab) n)) h
  simp only [pow_add,pow_one] at v ⊢
  nlinarith only [v]

theorem offdiagonal {x a b M : ℝ} (hm : 0 ≤ M) (ha : 0 ≤ a) (hb : b ≤ M)
    (ca : a ≤ M) (cs : x^2 ≤ a*b) : |x| ≤ M := by
  have h := (mul_le_mul_of_nonneg_left hb ha).trans (mul_le_mul_of_nonneg_right ca hm)
  rw [←sq_abs] at cs
  nlinarith [sq_nonneg (|x|-M),abs_nonneg x]

/-- Full four-dimensional smearing: a summable temporal kernel costs
one power of the maximum time-slice l1 weight; the small constant
remainder costs the square of the total l1 weight. -/
theorem smear {ι : Type*} [Fintype ι] (w : ι → ℝ) (K : ι → ι → ℝ) (ε M : ℝ)
    (pos : ∀ i, 0 ≤ w i) (row : ∀ i, ∑ j, w j*K i j ≤ M) :
    ∑ i, ∑ j, w i*w j*(K i j+ε) ≤ M*(∑ i,w i)+ε*(∑ i,w i)^2 := by
  have eqn (i : ι) : (∑ j, w i*w j*(K i j+ε)) =
      w i*(∑ j,w j*K i j)+w i*(∑ j,w j)*ε := by
    simp_rw [mul_add,Finset.sum_add_distrib]
    rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [eqn,Finset.sum_add_distrib]
  have a := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (row i) (pos i))
  rw [←Finset.sum_mul] at a
  rw [←Finset.sum_mul,←Finset.sum_mul]
  nlinarith only [a]

end
end YangMillsPhysicalWindowBound
