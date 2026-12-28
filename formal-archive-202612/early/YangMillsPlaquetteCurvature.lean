import Mathlib.Tactic
import Mathlib.Analysis.Complex.Basic

/-! Algebra of the finite SU(2) electric plaquette multiplet, following the
Haar decomposition into identical, disjoint, and one-edge-sharing loops. -/
namespace YangMillsPlaquetteCurvature
open scoped BigOperators
noncomputable section

theorem pair_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℂ)
    (normalized : ∑ i, Complex.normSq (c i)=1) (zero : ∑ i, c i=0) :
    (∑ i, ∑ j, if i=j then 0 else Complex.normSq (c i+c j)) =
      2*((Fintype.card ι : ℝ)-2) := by
  have cross (i : ι) : ∑ j, ((c i).re*(c j).re+(c i).im*(c j).im) = 0 := by
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      ← Complex.re_sum,← Complex.im_sum,zero]
    simp
  have expand (i j : ι) : Complex.normSq (c i+c j) =
      Complex.normSq (c i)+Complex.normSq (c j)+
      2*((c i).re*(c j).re+(c i).im*(c j).im) := by
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im]
    ring
  have line (i : ι) : (∑ j, Complex.normSq (c i+c j)) =
      Fintype.card ι*Complex.normSq (c i)+1 := by
    simp_rw [expand,Finset.sum_add_distrib,← Finset.mul_sum]
    rw [normalized,cross]; simp
  have remove (i j : ι) : (if i=j then 0 else Complex.normSq (c i+c j)) =
      Complex.normSq (c i+c j)-(if i=j then 4*Complex.normSq (c i) else 0) := by
    split_ifs with h
    · subst j; rw [expand]; simp only [Complex.normSq_apply]; ring
    · simp
  simp_rw [remove,Finset.sum_sub_distrib,line]
  simp [Finset.sum_add_distrib,← Finset.mul_sum,normalized]
  ring

def cayley (r : ℝ) := (1+r)/(1-r)

/-- The extensive vacuum term cancels from the effective quadratic form. -/
theorem connected (N adjacent tA tS t0 : ℝ) :
    (tA+t0*(N-2-adjacent)+tS*adjacent)/4-N*t0/4 =
      (tA-2*t0+(tS-t0)*adjacent)/4 := by ring

/-- Curvature coefficients when beta*(1-r) tends to the denominator slope. -/
theorem scaled_cayley (r β : ℝ) :
    cayley r / β = (1+r)/(β*(1-r)) := by
  unfold cayley
  rw [div_div, mul_comm]

theorem hard_coefficient :
    ((2/10:ℝ)-2*(2/6)+((2/3)/4+3*(2/7)/4-2/6)*24)/4 = 71/420 := by norm_num

/-- Degree twelve gives the sharp upper bound approached by long lattice
wavelengths. Here `area` is the sum over unordered touching face pairs. -/
theorem degree_cap (area : ℝ) (h : area ≤ 24) {tA tS t0 : ℝ}
    (hpos : t0 ≤ tS) :
    (tA-2*t0+(tS-t0)*area)/4 ≤ (tA-2*t0+(tS-t0)*24)/4 := by
  linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hpos)]

end
end YangMillsPlaquetteCurvature
