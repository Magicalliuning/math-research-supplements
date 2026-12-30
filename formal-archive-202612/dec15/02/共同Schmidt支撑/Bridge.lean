import Mathlib
namespace SchmidtBridge
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Signed cancellation in one column of the four-setting table.
    Z, G, W and T denote squared energies and the price contribution. -/
theorem transfer_identity (s Z G W T : ℝ) (C M : E)
    (a b g : Fin 4 → E)
    (hz : ∑ i, ‖a i‖^2 = Z) (hb : ∑ i, ‖b i‖^2 = 4*W)
    (hg : ∑ i, ‖g i‖^2 = G)
    (hs : ∑ i, ⟪a i, b i⟫ = 4*(W+T))
    (hr : ∀ i, a i - b i = g i + C)
    (hc : ∑ i, ⟪g i, C⟫ = s*‖C‖^2 - 4*⟪M,C⟫) :
    Z = G + 4*W + 8*T + 2*(s+2)*‖C‖^2 - 8*⟪M,C⟫ := by
  have h : ∑ i, ‖a i - b i‖^2 = ∑ i, ‖g i + C‖^2 := by
    exact Finset.sum_congr rfl fun i _ => by rw [hr]
  simp only [norm_sub_sq_real, norm_add_sq_real, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, hz, hb, hg, hs, hc] at h
  linarith only [h]

theorem transfer_lower (s Z G W T : ℝ) (C M : E)
    (hs : 5 < s) (hm : ‖M‖^2 ≤ W)
    (hh : Z = G + 4*W + 8*T + 2*(s+2)*‖C‖^2 - 8*⟪M,C⟫) :
    G + (4 - 8/(s+2))*W + 8*T ≤ Z := by
  have hp : 0 < s + 2 := by linarith
  have h := sq_nonneg ‖(s+2) • C - (2:ℝ) • M‖
  rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hp, abs_of_pos (by norm_num : (0:ℝ)<2), real_inner_comm M C] at h
  rw [hh]
  field_simp
  nlinarith only [h,hm]

theorem weighted_recovery (s h Z G W T U D : ℝ) (C M : E)
    (hs : 5 < s) (hh : 0 < h) (hm : ‖M‖^2 ≤ W) (ht : 0 ≤ T)
    (hc : D = G/h) (hd : h/32*U ≤ D)
    (hz : Z = G + 4*W + 8*T + 2*(s+2)*‖C‖^2 - 8*⟪M,C⟫) :
    h^2/32*U + (4 - 8/(s+2))*W ≤ Z := by
  have he := transfer_lower s Z G W T C M hs hm hz
  rw [hc] at hd
  have hg := (le_div_iff₀ hh).mp hd
  linarith only [hg,ht,he]

theorem bounded_external (d z w g c t : ℝ) (hd : d ≤ 2) (ht : 0 ≤ t)
    (hw : w ≤ t) (hg : g ≤ d*t) (hc : c ≤ d*t) (hz : z ≤ 2*w + g + 2*c) :
    z ≤ 8*t := by nlinarith

theorem opposite_pair (s : ℝ) (a b c : E)
    (hc : ⟪a+b,c⟫ = s * ‖c‖^2) :
    ‖a+c‖^2 + ‖b+c‖^2 =
    ‖a‖^2 + ‖b‖^2 + 2*(s+1)*‖c‖^2 := by
  rw [inner_add_left] at hc
  rw [norm_add_sq_real, norm_add_sq_real]
  linarith only [hc]

theorem two_row_detection (s h U : ℝ) (a b c : E)
    (hs : 5 < s) (hc : ⟪a+b,c⟫ = s * ‖c‖^2)
    (hm : h^2/32*U ≤ ‖a‖^2 + ‖b‖^2) (hh : h > 0) (hu : U > 0) :
    0 < ‖a+c‖^2 + ‖b+c‖^2 := by
  rw [opposite_pair s a b c hc]
  have : 0 < h^2/32*U := by positivity
  have : 0 < ‖a‖^2 + ‖b‖^2 := this.trans_le hm
  positivity

theorem faithful_test {W Z : Type*}
    [AddCommGroup W] [Module ℝ W] [AddCommGroup Z] [Module ℝ Z]
    (F : W →ₗ[ℝ] Z) (G : W →ₗ[ℝ] E)
    (hG : Function.Injective G) (t : ℝ) (ht : 0 < t)
    (bound : ∀ x, F x = 0 → t * ‖G x‖^2 ≤ 0) :
    Function.Injective F := by
  intro x y h
  have e := bound (x-y) (by rw [map_sub, h, sub_self])
  have z : G (x-y) = 0 := by
    by_contra ne
    have he := norm_pos_iff.mpr ne
    exact (not_lt_of_ge e) (by positivity)
  exact sub_eq_zero.mp (hG (z.trans (map_zero G).symm))

#print axioms opposite_pair
#print axioms two_row_detection
#print axioms faithful_test
#print axioms transfer_identity
#print axioms transfer_lower
#print axioms weighted_recovery
#print axioms bounded_external
end SchmidtBridge
