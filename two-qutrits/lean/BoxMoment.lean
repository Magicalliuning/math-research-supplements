import BoxStationary
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Interval
open Wave.Witness Wave.Edge Wave.Mom Wave.Cube Wave.SOS
noncomputable section

theorem fixed_penalty {k : ℕ} {W Q : Op} (hm : Best W Q) (h : Effect k Q) {x : Col}
    (hx : star x ⬝ᵥ x=1) :
    (2 * (W*Q).trace.re - 1)^2 * (wt W x)^2 ≤ 3 * wt (W*W) x := by
  let R := (2:ℝ) • Q - 1
  have le : wt (W*R*(W*R)ᴴ) x ≤ wt (W*W) x := by
    have h0 : (W*(1-R*Rᴴ)*Wᴴ).PosSemidef := h.contract.mul_mul_conjTranspose_same W
    have e : W*(1-R*Rᴴ)*Wᴴ=W*W-W*R*(W*R)ᴴ := by
      rw [Matrix.mul_sub,Matrix.sub_mul,mul_one,conjTranspose_mul,hm.1.1.1.eq]
      simp only [Matrix.mul_assoc]
    rw [e] at h0
    have u : 0≤wt (W*W-W*R*(W*R)ᴴ) x :=
      (Complex.nonneg_iff.mp (h0.conjTranspose_mul_mul_same (port x)).trace_nonneg).1
    rwa [wt_sub,sub_nonneg] at u
  have hp := wt_schwarz (W*R) hx
  have hh : wt (W*R) x = (2 * (W*Q).trace.re-1)*wt W x := by
    dsimp only [R]
    rw [Matrix.mul_sub,Matrix.mul_smul,mul_one,wt_sub,wt_smul,fixed_row hm]
    ring
  rw [hh,mul_pow] at hp
  exact hp.trans (mul_le_mul_of_nonneg_left le (by norm_num))

theorem fixed_upper {k : ℕ} {W Q : Op} (hm : Best W Q) (heff : Effect k Q) {c : ℝ} (hc : 0 ≤ c)
    (ht : 3 ≤ 4*c*(2*(W*Q).trace.re-1)^2) {x : Col} (hx : star x ⬝ᵥ x = 1) :
    (star x ⬝ᵥ defect W *ᵥ x).re ≤ c := by
  rw [defect,hm.1.2,one_smul,Matrix.sub_mulVec,dotProduct_sub,← tr_squeeze,
    ← tr_squeeze,Complex.sub_re]
  exact flat_top ht hc (fixed_penalty hm heff hx)
theorem fixed_cap {k : ℕ} {W Q : Op} (hm : Best W Q) (heff : Effect k Q) {c : ℝ} (hc : 0 ≤ c)
    (ht : 3 ≤ 4*c*(2*(W*Q).trace.re-1)^2) : Cap W c := by
  have he := mat_cap (defect_pos hm.1.1) (c:=c) fun x hx => fixed_upper hm heff hc ht hx
  have hh : (defect W).trace.re = 1-purity W := by
    rw [defect_trace,hm.1.2,one_pow,Complex.sub_re,Complex.one_re]; rfl
  rw [hh] at he
  exact he

theorem fixed_fourth {k : ℕ} {W Q : Op} (hm : Best W Q) (heff : Effect k Q) {c : ℝ} (hc : 0 ≤ c)
    (ht : 3 ≤ 4*c*(2*(W*Q).trace.re-1)^2) :
    10/9 * purity W ^ 2 - 2*(1-purity W)^2 + 2*c*max (1-purity W-c) 0 ≤
      fourth W + fourth (rowPT W) := by
  apply fourth_bound hm.1 (fixed_cap hm heff hc ht)
  apply fixed_cap hm.flip heff.flip hc
  rwa [← turn_mul,turn_trace]

end
end Wave.Interval
#print axioms Wave.Interval.fixed_penalty
#print axioms Wave.Interval.fixed_fourth

