import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Scalar parts of the SU(2) single-link Fisher estimate.
Geometric integration identities on the Haar three-sphere are supplied separately. -/
namespace YangMillsTaylorFisher
open scoped BigOperators
noncomputable section

theorem radial_laplacian {t : ℝ} (hl : -1 < t) (hu : t ≤ 1) :
    -(3:ℝ)/2 ≤ -3*t/(1+t) - (1-t^2)/(1+t)^2 := by
  have hd : 0 < 1+t := by linarith
  have id : -3*t/(1+t) - (1-t^2)/(1+t)^2 = -2+1/(1+t) := by
    field_simp; ring
  rw [id]
  have h : (1:ℝ)/2 ≤ 1/(1+t) := by
    apply div_le_div_of_nonneg_left (by norm_num) hd (by linarith)
  linarith

/-- The log-sum curvature includes a nonnegative score variance. -/
theorem log_mixture {ι : Type*} [Fintype ι] (w v c : ι → ℝ) (d : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hc : ∀ i, d ≤ c i) :
    d ≤ ∑ i, w i * (c i + v i^2) - (∑ i, w i*v i)^2 := by
  let b := ∑ i, w i*v i
  have hv := Finset.sum_nonneg (s := Finset.univ)
    (fun i _ => mul_nonneg (hw i) (sq_nonneg (v i-b)))
  have id : (∑ i, w i*(v i-b)^2) = (∑ i, w i*v i^2)-b^2 := by
    calc
      _ = ∑ i, ((w i*v i^2 - (w i*v i)*(2*b))+w i*b^2) :=
        Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
                       ← Finset.sum_mul,hs,one_mul]; change _ - b*(2*b)+b^2 = _; ring
  rw [id] at hv
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left (hc i) (hw i))
  rw [← Finset.sum_mul,hs,one_mul] at hh
  simp_rw [mul_add, Finset.sum_add_distrib]
  change d ≤ _ + _ - b^2
  linarith

theorem face_floor {D y moment I : ℝ} (hD : 0 ≤ D)
    (capacity : I ≤ 3*D/2) (hm : moment ≤ 1) (var : y^2 ≤ moment)
    (ward : 9*y^2 ≤ I*(1-moment)) :
    1-Real.sqrt (D/(D+6)) ≤ 1-y := by
  have hh := mul_le_mul_of_nonneg_right capacity (sub_nonneg.mpr hm)
  have hd := mul_le_mul_of_nonneg_left var hD
  have hy : y^2 ≤ D/(D+6) := (le_div_iff₀ (by linarith)).2 (by nlinarith)
  have hq := Real.sq_sqrt (div_nonneg hD (by linarith : 0 ≤ D+6))
  have hr := Real.sqrt_nonneg (D/(D+6))
  by_contra! hn
  have h1 : 0 < y - Real.sqrt (D/(D+6)) := by linarith
  nlinarith [mul_pos h1 (by linarith : 0 < y + Real.sqrt (D/(D+6)))]

/-- Ward identity for log(1-t) and Cauchy-Schwarz give the displayed input
bound for H = mean(1/(1-t)). It yields a small-ball bound linear in degree. -/
theorem hardy_budget {H I : ℝ} (hH : 0 ≤ H) (hI : 0 ≤ I)
    (ward : H-2 ≤ Real.sqrt (2*I*H)) : H ≤ 4+2*I := by
  have hs := Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hI) hH)
  have hn := Real.sqrt_nonneg (2*I*H)
  by_contra! h
  have ha : 0 < H-2 := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr ward) (by linarith : 0 ≤ Real.sqrt (2*I*H)+(H-2)),
    sq_nonneg (H/2-I), mul_pos (by linarith : 0 < H-4-2*I) (by linarith : 0 < H)]

/-- A separated one-face event lower-bounds total variation. -/
theorem separation {p q δ B β K : ℝ} 
    (markov : 1-p ≤ B/(β*δ)) (small : q ≤ (4+18*K)*δ) :
    1 - B/(β*δ) - (4+18*K)*δ ≤ p-q := by linarith

end
end YangMillsTaylorFisher
