import WickSwitch

/-! Determinant contraction inequality, before eigenvalue estimates. -/
noncomputable section
open Matrix
namespace Qutrit.Wick

def tr2 {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) := (A*A).trace
def tr3 {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) := (A*A*A).trace

theorem determinant_contraction (W : Big) (h : W.trace = 1) :
    moment (fun v => 6 * (slice W v).det) =
      1 + 3*tr2 (marginalB W) + 2*tr3 (marginalB W)
      - 3*(tr2 (marginalA W) + tr2 W + 2*both W + 2*sideB W) +
      2*(tr3 (marginalA W)+3*sideA W+tr3 W+tr3 (revA W)) := by
  have he : (fun v => 6 * (slice W v).det) = (fun v => (slice W v).trace ^ 3) -
      (3 : ℂ) • (fun v => (slice W v).trace * (slice W v * slice W v).trace) +
      (2 : ℂ) • (fun v => (slice W v * slice W v * slice W v).trace) := by
    funext v
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,det_trace,mul_assoc]
  rw [he,map_add,map_sub,map_smul,map_smul,first_contraction,expand_second,expand_third,h]
  simp only [smul_eq_mul,one_pow,one_mul,mul_one,tr2,tr3]

theorem cubic_contraction {W : Big} (hp : BlockPositive W) (ht : W.trace = 1) :
    3*(both W).re - (tr3 (marginalA W)).re - (tr3 (marginalB W)).re ≤
      (tr3 W).re + (tr3 (revA W)).re - (3*(tr2 W).re-1)/2 := by
  have h := slice_det hp
  have k := slice_det (switch_block hp)
  have hs : sideB (switch W) = sideA W := by rw [← side_swap,twice_switch]
  have he : tr3 (revA (switch W)) = tr3 (revA W) := switch_cube_rev _
  rw [determinant_contraction W ht] at h
  rw [determinant_contraction (switch W) ((switch_tr W).trans ht),
    switch_a,switch_b,side_swap,hs,both_swap,he] at k
  simp only [tr2,tr3,switch_mul,switch_tr] at k h
  norm_num [Complex.add_re,Complex.sub_re,Complex.mul_re] at h k
  unfold tr3 tr2
  linarith

#print axioms cubic_contraction
end Qutrit.Wick
