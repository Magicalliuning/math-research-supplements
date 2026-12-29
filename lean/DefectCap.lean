import MargStat
open Matrix Zeta2
open scoped ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Witness
noncomputable section

open Wave.Cube

theorem flat_top {c u a e : ℝ} (hu : 3 ≤ 4*c*(2*u-1)^2) (hp : 0 ≤ c)
    (h : (2*u-1)^2 * a^2 ≤ 3 * e) : a-e ≤ c := by
  have hu' : 0 < (2*u-1)^2 := by
    by_contra! hz
    linarith only [hu,mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 4*c) hz]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 12*(2*u-1)^2)
  linarith only [hu,mul_le_mul_of_nonneg_left h hu'.le,sq_nonneg (2*(2*u-1)^2*a-3)]

theorem defect_pos {W : Op} (hw : BP W) : (defect W).PosSemidef := by
  rw [← loss_first hw.1]
  exact marg_pos (loss_bp hw)
theorem defect_upper {k : ℕ} {W Q : Op} (hm : MaxPair k W Q) {c : ℝ} (hc : 0 ≤ c)
    (ht : 3 ≤ 4*c*(2*(W*Q).trace.re-1)^2) {x : Col} (hx : star x ⬝ᵥ x = 1) :
    (star x ⬝ᵥ defect W *ᵥ x).re ≤ c := by
  rw [defect,hm.1.2,one_smul,Matrix.sub_mulVec,dotProduct_sub,← tr_squeeze,
    ← tr_squeeze,Complex.sub_re]
  exact flat_top ht hc (unit_penalty hm hx)
theorem three_cap (x y z c : ℝ) (hx : x ∈ Set.Icc 0 c)
    (hy : y ∈ Set.Icc 0 c) (hz : z ∈ Set.Icc 0 c) :
    x^2+y^2+z^2 ≤ (x+y+z)^2 - 2*c*max (x+y+z-c) 0 := by
  rcases le_total (x+y+z-c) 0 with h|h
  · rw [max_eq_right h]
    linarith only [mul_nonneg hx.1 hy.1,mul_nonneg hy.1 hz.1,mul_nonneg hx.1 hz.1]
  rw [max_eq_left h]
  rcases le_total (x+z) c with h|h
  · linarith only [mul_nonneg (sub_nonneg.mpr hy.2) (sub_nonneg.mpr h), mul_nonneg hx.1 hz.1]
  · linarith only [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hz.2),
      mul_nonneg hy.1 (sub_nonneg.mpr h)]

theorem mat_cap {A : Mat} (ha : A.PosSemidef) {c : ℝ}
    (h : ∀ x : Col, star x ⬝ᵥ x = 1 → (star x ⬝ᵥ A *ᵥ x).re ≤ c) :
    (tsq A).re ≤ A.trace.re^2 - 2*c*max (A.trace.re-c) 0 := by
  let s := ha.isHermitian.eigenvalues
  obtain ⟨hu,he⟩ := standard ha.isHermitian
  rw [he] at h
  have hp (i : I3) : s i ∈ Set.Icc 0 c := by
    have hs := h _ (unit_col hu i)
    rw [model_col hu,Complex.ofReal_re] at hs
    exact ⟨ha.eigenvalues_nonneg i, hs⟩
  rw [he,model_energy hu,model_trace hu,Complex.ofReal_re,Fin.sum_univ_three,Fin.sum_univ_three]
  exact three_cap _ _ _ _ (hp 0) (hp 1) (hp 2)

theorem max_cap {k : ℕ} {W Q : Op} (hm : MaxPair k W Q) {c : ℝ} (hc : 0 ≤ c)
    (ht : 3 ≤ 4*c*(2*(W*Q).trace.re-1)^2) : Cap W c := by
  have he := mat_cap (defect_pos hm.1.1) (c:=c) fun x hx => defect_upper hm hc ht hx
  have hh : (defect W).trace.re = 1-purity W := by
    rw [defect_trace,hm.1.2,one_pow,Complex.sub_re,Complex.one_re]; rfl
  rw [hh] at he
  exact he

theorem max_fourth {k : ℕ} {W Q : Op} (hm : MaxPair k W Q) {c : ℝ} (hc : 0 ≤ c)
    (ht : 3 ≤ 4*c*(2*(W*Q).trace.re-1)^2) :
    10/9 * purity W ^ 2 - 2*(1-purity W)^2 + 2*c*max (1-purity W-c) 0 ≤
      fourth W + fourth (rowPT W) := by
  apply fourth_bound hm.1 (max_cap hm hc ht)
  apply max_cap (turn_max hm) hc
  rwa [← turn_mul,turn_trace]

end
end Wave.Witness

#print axioms Wave.Witness.max_fourth
