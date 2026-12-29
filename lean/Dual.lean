import Separation
open Matrix Zeta2
open scoped ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Witness
noncomputable section

def BP (W : Op) : Prop :=
  W.IsHermitian ∧ ∀ x y : Col, 0 ≤ (star (tensorCol x y) ⬝ᵥ W *ᵥ tensorCol x y).re
def Normal (W : Op) : Prop := BP W ∧ W.trace = 1
def Upper (m : ℕ) (b : ℝ) : Prop :=
  ∀ W Q : Op, Normal W → Q.IsHermitian → Q*Q=Q → Q.rank=m → (W * Q).trace.re ≤ b

theorem kprod (x y : Col) : ket (tensorCol x y) = ket x ⊗ₖ ket y := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [ket,tensorCol,vecMulVec]
  ring

theorem positive_all {f : Lf}
    (h : ∀ x y : Col, star x ⬝ᵥ x=1 → star y ⬝ᵥ y=1 →
      0 < f (ket x ⊗ₖ ket y)) (x y : Col) : 0 ≤ f (ket x ⊗ₖ ket y) := by
  rcases (mass_nonneg x).eq_or_lt with e|hx
  · rw [mass_zero e.symm]
    simp [ket]
  rcases (mass_nonneg y).eq_or_lt with e|hy
  · rw [mass_zero e.symm]
    simp [ket]
  obtain ⟨ax,bx⟩ := unit_normalize hx (dot_mass x)
  obtain ⟨ay,by'⟩ := unit_normalize hy (dot_mass y)
  have hh := h _ _ ax ay
  rw [← bx,← by',ket_scale _ (√(mass x)),ket_scale _ (√(mass y)),Matrix.smul_kronecker,Matrix.kronecker_smul,
    map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  exact mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) hh.le)

theorem dual_separation {A : Op} (ha : A.IsHermitian) (ht : 0 < A.trace.re)
    (hn : ¬ Sep A) : ∃ W : Op, Normal W ∧ (W*A).trace.re < 0 := by
  obtain ⟨f,hf,hk⟩ := sep_functional ht hn
  have h := trace_functional_pos f hk
  have hs := herm_h f
  let c := (herm f).trace.re⁻¹
  have hc : 0 < c := inv_pos.mpr h
  refine ⟨c • herm f,⟨⟨?_,?_⟩,?_⟩,?_⟩
  · change (c • herm f)ᴴ = c • herm f
    rw [Matrix.conjTranspose_smul,star_trivial,hs.eq]
  · intro x y
    rw [← trace_form,Matrix.smul_mul,tr_real_scale,herm_trace f _ (ket_pos _).isHermitian,kprod]
    exact mul_nonneg hc.le (positive_all hk _ _)
  · rw [trace_smul,Complex.real_smul,realtrace _ hs]
    unfold c
    rw [Complex.ofReal_inv,inv_mul_cancel₀]
    exact_mod_cast h.ne'
  · rw [Matrix.smul_mul,tr_real_scale,herm_trace f _ ha]
    exact mul_neg_of_pos_of_neg hc hf

theorem duality {k m : ℕ} (hm : k + m = 9) {t : ℝ} (ht : 0 < t)
    (hu : Upper m (1+t⁻¹)) : AllSep k t := by
  intro P hh hp hr
  have hs : (1+t • P).PosSemidef := PosSemidef.one.add ((project_pos hh hp).smul ht.le)
  have hh' : 0 < (1+t • P).trace.re := by
    rw [trace_add,Complex.add_re,trace_one,tr_real_scale,trace_rank hh hp,hr]
    simp only [Idx,I3,Fintype.card_prod,Fintype.card_fin,Complex.natCast_re]
    positivity
  by_contra h
  obtain ⟨W,hw,hn⟩ := dual_separation hs.isHermitian hh' h
  have hq : (1-P).rank = m := by
    have e := trace_complement hh hp
    rw [trace_rank (isHermitian_one.sub hh) (compl_idem hp),hr,Complex.natCast_re] at e
    have he : (k:ℝ)+(m:ℝ) = 9 := by exact_mod_cast hm
    exact_mod_cast (show ((1-P).rank:ℝ) = m by linarith)
  have H := hu W (1-P) hw (isHermitian_one.sub hh) (compl_idem hp) hq
  rw [mul_sub,mul_one,trace_sub,hw.2,Complex.sub_re,Complex.one_re] at H
  rw [Matrix.mul_add,mul_one,Matrix.mul_smul,trace_add,hw.2,Complex.add_re,
    Complex.one_re,tr_real_scale] at hn
  linarith only [hn,mul_le_mul_of_nonneg_left H ht.le,mul_inv_cancel₀ ht.ne']
end
end Wave.Witness
#print axioms Wave.Witness.duality

