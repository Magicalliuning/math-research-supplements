import TwoRows

/-! Compressing a positive rank-one reward minus a positive penalty.
The chosen mark attains the whole reward and can only reduce the penalty.
No inverse of an operator is required. -/
noncomputable section
open Matrix WithLp
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius ComplexConjugate Real
namespace Qutrit.U117
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem mark_at {N : SqM I} (hn : N.PosSemidef) (z : I → ℂ) :
    ∃ u : I → ℂ, (N-mark u).PosSemidef ∧ ‖star z ⬝ᵥ u‖^2 = energy N z := by
  have h := energy_nonneg hn z
  rcases h.eq_or_lt with he|he
  · exact ⟨0,by simpa [mark] using hn,by simp [he.symm]⟩
  let r := √(energy N z)
  have hr : 0 < r := Real.sqrt_pos.mpr he
  have hr2 : r^2 = energy N z := Real.sq_sqrt h
  let u := r⁻¹ • (N *ᵥ z)
  have ee (y : I → ℂ) :
      ‖star u ⬝ᵥ y‖^2 = ‖star z ⬝ᵥ (N *ᵥ y)‖^2 / energy N z := by
    have hstar : star u = r⁻¹ • star (N *ᵥ z) := by simp [u]
    rw [hstar, star_mulVec,hn.1.eq,smul_dotProduct, ← dotProduct_mulVec,norm_smul,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),mul_pow,inv_pow,hr2,div_eq_inv_mul]
  have hm : (mark u).IsHermitian := (posSemidef_vecMulVec_self_star u).1
  refine ⟨u,psd_of_energy (hn.1.sub hm) ?_,?_⟩
  · intro y
    rw [energy_sub,mark_energy,ee,sub_nonneg,div_le_iff₀ he,mul_comm (energy N y)]
    exact psd_cs hn z y
  · have hi := (Complex.nonneg_iff.mp (hn.dotProduct_mulVec_nonneg z)).2
    rw [star_dotProduct z u,norm_star,ee]
    have ha : star z ⬝ᵥ (N *ᵥ z) = ((energy N z) : ℂ) := by
      apply Complex.ext
      · rfl
      · exact hi.symm
    rw [ha,Complex.norm_real,Real.norm_eq_abs,sq_abs,sq,mul_div_cancel_right₀ _ he.ne']

omit [Fintype I] in
theorem mark_monotone {M N : SqM I} {u : I → ℂ} (hm : (M-N).PosSemidef)
    (hu : (N-mark u).PosSemidef) : (M-mark u).PosSemidef := by
  simpa only [sub_add_sub_cancel] using hm.add hu

theorem two_col_sq (F : Twin I) (u : I → ℂ) :
    sqLen (Fᴴ *ᵥ u) =
      ‖star u ⬝ᵥ (F.col 0)‖^2 + ‖star u ⬝ᵥ (F.col 1)‖^2 := by
  have he (i : Fin 2) : (Fᴴ *ᵥ u) i = star (star u ⬝ᵥ (F.col i)) :=
    star_dotProduct (F.col i) u
  rw [sqLen_sum,Fin.sum_univ_two,he,he,norm_star,norm_star]

def feeRow (F : Twin I) (r : ℝ) (T N : SqM I) (z : I → ℂ) : ℝ :=
  1 + energy T (F.col 0) - r*a F*energy N z + energy N (F.col 1)

theorem mark_cost {T N : SqM I} (ht : (T-N).PosSemidef) (hn : N.PosSemidef)
    (z : I → ℂ) :
    ∃ u : I → ℂ, (T-mark u).PosSemidef ∧
      ∀ F : Twin I, ∀ r : ℝ, charge F r u z ≤ feeRow F r T N z := by
  obtain ⟨u,hu,he⟩ := mark_at hn z
  have hh := mark_monotone ht hu
  refine ⟨u,hh,fun F r => ?_⟩
  have h0 := energy_nonneg hh (F.col 0)
  have h1 := energy_nonneg hu (F.col 1)
  rw [energy_sub,mark_energy] at h0 h1
  rw [charge,feeRow,two_col_sq,he]
  linarith

#print axioms mark_at
#print axioms mark_cost
end Qutrit.U117

namespace Qutrit.U117
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def gramSum (P : Matrix I J ℂ) (V : Matrix I K ℂ) := P*Pᴴ+V*Vᴴ

theorem normalized_dual (F G : Twin I) {r : ℝ} (hr : 0 < r)
    (ha : 0 < a G) (hab : a G ≤ a F)
    (hh : ‖perturbGram F G r‖^2 ≤ 4)
    (P₀ P₁ : Matrix I J ℂ) (V₀ V₁ : Matrix I K ℂ)
    (h0 : ‖P₀‖^2 + ‖V₀‖^2 = 1) (h1 : ‖P₁‖^2 + ‖V₁‖^2 = 1)
    {N₀ N₁ : SqM I}
    (hn0 : N₀.PosSemidef) (hn1 : N₁.PosSemidef)
    (hm0 : (gramSum P₀ V₀ - N₀).PosSemidef)
    (hm1 : (gramSum P₁ V₁ - N₁).PosSemidef)
    {z : I → ℂ} (hz : sqLen z = 1) (s t : ℝ) :
    0 ≤ s^2 * feeRow F r (gramSum P₀ V₀) N₀ z +
      t^2 * feeRow G r (gramSum P₁ V₁) N₁ z +
      2*s*t*((F*Gᴴ)*(P₀*P₁ᴴ+V₁*V₀ᴴ)ᴴ).trace.re := by
  obtain ⟨u,hu,hfu⟩ := mark_cost hm0 hn0 z
  obtain ⟨v,hv,hgv⟩ := mark_cost hm1 hn1 z
  have hd0 : Dom P₀ V₀ u := ⟨h0,hu⟩
  have hd1 : Dom P₁ V₁ v := ⟨h1,hv⟩
  exact (twin_nonnegative F G hr ha hab hh hd0 hd1 hz s t).trans
    (add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left (hfu F r) (sq_nonneg _))
      (mul_le_mul_of_nonneg_left (hgv G r) (sq_nonneg _))) _)

#print axioms normalized_dual
end Qutrit.U117
