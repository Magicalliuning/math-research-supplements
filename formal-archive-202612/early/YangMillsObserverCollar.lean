import YangMillsJointObserver

namespace YangMillsObserverCollar
open MeasureTheory Set YangMillsJointObserver
noncomputable section

/-- Strict positivity for the same joint kernel at all spatial momenta,
including rest and massless momenta. -/
theorem positive {E q y : ℝ} (hE : 0 < E) (lo : E < y) (hi : y < 2*E) :
    0 < observe (E,q,y) := by
  let U := {z : ℝ | E*Real.sqrt (1+z^2) < y+q*z ∧ y+q*z < 2*E} ∩ Ioo (-2) 2
  have op : IsOpen U := ((isOpen_lt (f := fun z : ℝ => E*Real.sqrt (1+z^2))
    (g := fun z : ℝ => y+q*z) (by fun_prop) (by fun_prop)).inter
    (isOpen_lt (f := fun z : ℝ => y+q*z) (g := fun _ => 2*E) (by fun_prop) continuous_const)).inter isOpen_Ioo
  have pt : 0 ∈ U := by simpa [U] using And.intro lo hi
  let B := Icc (-2:ℝ) 2
  let f := test (E,q,y)
  have intg : IntegrableOn f B := by
    apply Integrable.mono' (integrableOn_const (C := (1:ℝ)) (by simp [B, Real.volume_Icc]))
    · unfold f test
      apply Measurable.aestronglyMeasurable
      exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const
    · apply ae_of_all
      intro z
      have hh := bound (E,q,y) hE z
      rw [Real.norm_eq_abs, abs_of_nonneg hh.1]
      exact hh.2
  apply div_pos _ (mul_pos (by norm_num) hE)
  apply (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun z => (bound (E,q,y) hE z).1) intg).mpr
  have sub : U ⊆ Function.support f := by
    intro z hz
    change test (E,q,y) z ≠ 0
    unfold test
    rw [if_pos (show E*Real.sqrt (1+z^2)<y+q*z from hz.1.1)]
    exact ne_of_gt <| lt_max_of_lt_right <| sub_pos.mpr ((div_lt_iff₀ hE).mpr hz.1.2)
  have incl : U ⊆ B := fun z hz => ⟨hz.2.1.le,hz.2.2.le⟩
  calc
    0 < volume U := op.measure_pos volume ⟨_,pt⟩
    _ = volume.restrict B U := by rw [Measure.restrict_apply op.measurableSet, inter_eq_left.mpr incl]
    _ ≤ _ := measure_mono sub

/-- Physical energies visible to the bounded boosts stay in a compact
interval at each positive observed energy. -/
theorem strip {E q y z : ℝ} (hE : 0 < E) (hq : |q| ≤ E)
    (hz : test (E,q,y) z ≠ 0) : y/4 < E ∧ E < 4*y := by
  unfold test at hz
  split_ifs at hz with edge
  · change E*Real.sqrt (1+z^2) < y+q*z at edge
    have top : (y+q*z)/E < 2 := by
      by_contra! h
      apply hz
      exact max_eq_left (by linarith)
    have cap := (div_lt_iff₀ hE).mp top
    have root : Real.sqrt (1+z^2) < 2 := by nlinarith [edge,cap]
    have sq := Real.sq_sqrt (show 0 ≤ 1+z^2 by positivity)
    have zcap : |z| < 7/4 := by
      by_contra! h
      nlinarith [sq_abs z, mul_self_le_mul_self (by norm_num : (0:ℝ)≤7/4) h,
        mul_self_lt_mul_self (Real.sqrt_nonneg _) root]
    have dual : |z|+1/4 < Real.sqrt (1+z^2) := by
      by_contra! h
      nlinarith [mul_self_le_mul_self (Real.sqrt_nonneg _) h,sq_abs z]
    have prod : |q*z| ≤ E*|z| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)
    have left : q*z ≤ E*|z| := (le_abs_self _).trans prod
    have right : -(E*|z|) ≤ q*z := (neg_le_neg prod).trans (neg_abs_le _)
    constructor
    · nlinarith [mul_lt_mul_of_pos_left zcap hE]
    · nlinarith [mul_lt_mul_of_pos_left dual hE]
  · contradiction
end
end YangMillsObserverCollar
