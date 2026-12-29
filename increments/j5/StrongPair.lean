import Primal
import WeakSplit

/-! Residual corner for the large weak row, zero weak row and zero
second strong component. The Frobenius estimate covers both orientations. -/
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius Real
namespace Qutrit.U117
variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem edge_energy (A B X : SqM I) (z : I ⊕ I → ℂ) :
    energy (fromBlocks A X Xᴴ B) z =
      energy A (z ∘ Sum.inl) + energy B (z ∘ Sum.inr) +
      2*(star (z ∘ Sum.inl) ⬝ᵥ (X *ᵥ (z ∘ Sum.inr))).re := by
  let u := z ∘ Sum.inl
  let v := z ∘ Sum.inr
  have he : star v ⬝ᵥ (Xᴴ *ᵥ u) = star (star u ⬝ᵥ (X *ᵥ v)) := by
    rw [adjoint_inner,conjTranspose_conjTranspose,star_dotProduct (X *ᵥ v) u]
  have he' : star z ⬝ᵥ ((fromBlocks A X Xᴴ B) *ᵥ z) =
      star u ⬝ᵥ ((A *ᵥ u) + (X *ᵥ v)) + star v ⬝ᵥ ((Xᴴ *ᵥ u) + (B *ᵥ v)) := by
    rw [fromBlocks_mulVec]
    simp only [dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
    rfl
  unfold energy
  rw [he',dotProduct_add,dotProduct_add,he]
  simp only [Complex.add_re,Complex.star_def,Complex.conj_re,u,v]
  ring

theorem strong_psd {A B X : SqM I} (ha : A.IsHermitian) (hb : B.IsHermitian)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : ‖X‖^2 ≤ s*t)
    (hA : ∀ z, s*sqLen z ≤ energy A z) (hB : ∀ z, t*sqLen z ≤ energy B z) :
    (fromBlocks A X Xᴴ B).PosSemidef := by
  apply psd_of_energy (IsHermitian.fromBlocks ha (by simp) hb)
  intro z
  rw [edge_energy]
  let u := z ∘ Sum.inl
  let v := z ∘ Sum.inr
  let w := star u ⬝ᵥ (X *ᵥ v)
  have hc : w.re^2 ≤ (s*sqLen u)*(t*sqLen v) := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm w) 2
    rw [sq_abs] at hh
    refine hh.trans ((dot_sq_le _ _).trans ?_)
    have hv := (sqLen_mul X v).trans (mul_le_mul_of_nonneg_right hx (sqLen_nn _))
    exact (mul_le_mul_of_nonneg_left hv (sqLen_nn u)).trans_eq (by ring)
  have h := amortize (mul_nonneg hs (sqLen_nn _)) (mul_nonneg ht (sqLen_nn _)) hc 1 1
  change 0 ≤ energy A u + energy B v + 2*w.re
  linarith [hA u,hB v]

def retain (F : Twin I) (r : ℝ) := side F - (r*a F) • (1 : SqM I)

theorem retain_herm (F : Twin I) (r : ℝ) : (retain F r).IsHermitian :=
  (side_herm F).sub (isHermitian_one.smul (by rfl))

theorem retain_energy (F : Twin I) (r : ℝ) (z : I → ℂ) :
    (1-r*a F)*sqLen z ≤ energy (retain F r) z := by
  rw [retain,energy_sub,side,energy_add,energy_scale,mark_energy,energy,one_mulVec,
    sqLen_dot,Complex.ofReal_re]
  linarith [sq_nonneg ‖star (F.col 0) ⬝ᵥ z‖]

theorem simple_corner (F G : Twin I) {r : ℝ} (hr : 0 ≤ r)
    (hh : ‖perturbGram F G r‖^2 ≤ 4) (hcase : r = 0 ∨ 1 ≤ r ∨ a G = 0) :
    LocalPPT (retain F r) (F*Gᴴ) (retain G r) := by
  obtain ⟨hs,hx,_⟩ := basic_budget hh
  have ha : 0 ≤ a F := sqLen_nn _
  have hb : 0 ≤ a G := sqLen_nn _
  have h0 : 0 ≤ 1-r*a F := by nlinarith [sq_nonneg (r-a F)]
  have h1 : 0 ≤ 1-r*a G := by nlinarith [sq_nonneg (r-a G)]
  have hd : D (a F) (a G) r ≤ (1-r*a F)*(1-r*a G) := by
    unfold D
    rcases hcase with h|h|h
    · rw [h]; nlinarith [sq_nonneg (a F-a G)]
    · linarith [sq_nonneg (a F+a G-r), mul_nonneg (by nlinarith : 0 ≤ r^2-1)
        (mul_nonneg ha hb)]
    · rw [h]; nlinarith [sq_nonneg (a F-r)]
  constructor
  · exact strong_psd (retain_herm ..) (retain_herm ..) h0 h1 (hx.trans hd)
      (retain_energy F r) (retain_energy G r)
  · have he := strong_psd (X := (F*Gᴴ)ᴴ) (retain_herm F r) (retain_herm G r) h0 h1
      (by rw [frobenius_norm_conjTranspose]; exact hx.trans hd)
      (retain_energy F r) (retain_energy G r)
    rwa [conjTranspose_conjTranspose] at he

#print axioms simple_corner
end Qutrit.U117
