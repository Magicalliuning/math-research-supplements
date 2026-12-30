import YangMillsPairedShift

namespace YangMillsMatrixBalls
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsPlaquette YangMillsWilsonLink Set
open scoped Matrix.Norms.Frobenius BigOperators
noncomputable section
variable {g : GaugeGroup}

def chord (u v : g.image) : ℝ := ‖u.val.val-v.val.val‖

private theorem hs_square {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖A‖^2 = (A * A.conjTranspose).trace.re := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.mul_conj,
    Complex.re_sum, ← Complex.sq_norm, -Complex.ofReal_pow]

theorem chord_penalty (u : g.image) :
    chord u 1 ^ 2 = 2*((g.n+1:ℕ):ℝ)*penalty u := by
  let A := u.val.val
  have hu : A*A.conjTranspose = 1 := Matrix.mem_unitaryGroup_iff.mp u.val.property
  have expand : (A-1)*(A-1).conjTranspose = 1-A.conjTranspose-A+1 := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, mul_sub, sub_mul, hu, one_mul, mul_one]
    abel
  change ‖A-1‖^2 = 2*((g.n+1:ℕ):ℝ)*(1-A.trace.re/_)
  rw [hs_square, expand]
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_conjTranspose,
    Complex.add_re, Complex.sub_re, Complex.star_def, Complex.conj_re]
  simp
  field_simp
  ring

theorem chord_left (h u v : g.image) : chord (h*u) (h*v) = chord u v := by
  let H := h.val.val
  let D := u.val.val-v.val.val
  have hh : H.conjTranspose * H = 1 := Matrix.mem_unitaryGroup_iff'.mp h.val.property
  change ‖H*u.val.val-H*v.val.val‖ = ‖D‖
  rw [← mul_sub]
  change ‖H*D‖ = ‖D‖
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [hs_square, hs_square, Matrix.conjTranspose_mul]
  rw [show H*D*(D.conjTranspose*H.conjTranspose) = (H*(D*D.conjTranspose))*H.conjTranspose by simp only [mul_assoc]]
  rw [Matrix.trace_mul_comm _ H.conjTranspose, ← mul_assoc H.conjTranspose H, hh, one_mul]

theorem chord_right (u v h : g.image) : chord (u*h) (v*h) = chord u v := by
  let H := h.val.val
  let D := u.val.val-v.val.val
  have hh : H*H.conjTranspose = 1 := Matrix.mem_unitaryGroup_iff.mp h.val.property
  change ‖u.val.val*H-v.val.val*H‖ = ‖D‖
  rw [← sub_mul]
  change ‖D*H‖ = ‖D‖
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [hs_square, hs_square, Matrix.conjTranspose_mul, mul_assoc, ← mul_assoc H, hh, one_mul]

theorem chord_inv (u v : g.image) : chord u⁻¹ v⁻¹ = chord u v := by
  change ‖u.val.val.conjTranspose-v.val.val.conjTranspose‖ = _
  rw [← Matrix.conjTranspose_sub, Matrix.frobenius_norm_conjTranspose]
  rfl

theorem chord_triangle (u v w : g.image) : chord u w ≤ chord u v + chord v w :=
  by simpa only [chord, ← dist_eq_norm] using dist_triangle u.val.val v.val.val w.val.val

theorem radial_interval (hg : g.IsSimple) :
    ∃ D : ℝ, 0 < D ∧ ∀ s ∈ Icc 0 D, ∃ u : g.image, chord u 1 = s := by
  obtain ⟨X,hX,Y,_,hne⟩ := hg.1
  let f := fun t : ℝ => NormedSpace.exp (t • X)
  have cf : Continuous f := (differentiable_exp_smul_const ℝ X).continuous
  have f0 : f 0 = 1 := by simp [f]
  have exists_t : ∃ t, f t ≠ 1 := by
    by_contra! h
    have eqn : f = fun _ => 1 := funext h
    have hd := hasDerivAt_exp_smul_const X (0:ℝ)
    simp only [zero_smul,NormedSpace.exp_zero,one_mul] at hd
    change HasDerivAt f X 0 at hd
    rw [eqn] at hd
    have : X = 0 := by simpa using hd.deriv.symm
    simp [this] at hne
  obtain ⟨t,ht⟩ := exists_t
  let rad := fun t => ‖f t-1‖
  have cr : Continuous rad := (cf.sub continuous_const).norm
  refine ⟨rad t,norm_pos_iff.mpr (sub_ne_zero.mpr ht),?_⟩
  intro s hs
  have hs' : s ∈ Icc (rad 0) (rad t) := by simpa [rad,f0] using hs
  obtain ⟨b,hb⟩ := intermediate_value_univ 0 t cr hs'
  obtain ⟨u,hu⟩ := (g.generates X).mp hX b
  change u.val.val = f b at hu
  exact ⟨u,by change ‖u.val.val-1‖ = s; rw [hu]; exact hb⟩

end
end YangMillsMatrixBalls
