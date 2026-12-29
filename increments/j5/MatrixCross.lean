import BasisChange
import Payment
import Geometry

/-! Passing the real part of the actual mixed matrix trace through the
finite arrays. The outstanding geometric lower bound is isolated in hlow. -/
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius Real
namespace Qutrit.U117
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def score (Y : SqM I) (u v : I → ℂ) : ℝ :=
  1-‖Y‖^2 + (sqLen (Yᴴ *ᵥ u) + sqLen (Y *ᵥ v))/2

theorem score_upper {Y : SqM I} {u v : I → ℂ} (hu : sqLen u ≤ 1) (hv : sqLen v ≤ 1) :
    score Y u v ≤ 1 := by
  have h1 := sqLen_mul Yᴴ u
  have h2 := sqLen_mul Y v
  rw [frobenius_norm_conjTranspose] at h1
  unfold score
  linarith [mul_le_mul_of_nonneg_left hu (sq_nonneg ‖Y‖),
    mul_le_mul_of_nonneg_left hv (sq_nonneg ‖Y‖)]

theorem mixed_norm (P₀ P₁ : Matrix I J ℂ) (V₀ V₁ : Matrix I K ℂ)
    (h0 : ‖P₀‖^2+‖V₀‖^2=1) (h1 : ‖P₁‖^2+‖V₁‖^2=1) :
    ‖P₀*P₁ᴴ+V₁*V₀ᴴ‖^2 ≤ 1 := by
  rw [← join_cross]
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (frobenius_norm_mul _ _) 2)
  rw [mul_pow,frobenius_norm_conjTranspose,join_sq,join_sq]
  have hh : (‖P₀‖^2+‖V₁‖^2) + (‖P₁‖^2+‖V₀‖^2) = 2 := by linarith
  nlinarith [sq_nonneg ((‖P₀‖^2+‖V₁‖^2) - (‖P₁‖^2+‖V₀‖^2))]

theorem matrix_cross (X Y : SqM I)
    {u v : I → ℂ} (hu : sqLen u ≤ 1) (hv : sqLen v ≤ 1)
    (hY : ‖Y‖^2 ≤ 1) (hq : ‖star u ⬝ᵥ (Y *ᵥ v)‖^2 ≤ (score Y u v)^2)
    {T G c : ℝ} (hT : 0 < T) (ht : T ≤ 1/2)
    (hg : 0 < G) (hg' : G ≤ 1/2) (htg : 3*G = 2*T*(1+G))
    (hlow : 3*c^2/4 ≤ score Y u v) (hc : c^2 ≤ 1) :
    (X*Yᴴ).trace.re^2 ≤ (1-T*c^2)*‖X‖^2 +
      G*(sqLen (Xᴴ *ᵥ u)+sqLen (X *ᵥ v)) := by
  classical
  obtain ⟨A,x,ha,hx,hax⟩ := mark_axes hu
  obtain ⟨B,y,hb,hy,hby⟩ := mark_axes hv
  let xx := fun ij : I × I => x ij.1
  let yy := fun ij : I × I => y ij.2
  let R := coordinates A B X
  let S := coordinates A B Y
  have h1 : 0 ≤ 1 - ∑ i, sqEntries S i := by
    rw [sum_sqEntries,coords_frob ha hb]; linarith
  have h2 : (∑ i, (xx i + yy i) * sqEntries S i) =
      2*(score Y u v - (1 - ∑ i, sqEntries S i)) := by
    simp only [add_mul, Finset.sum_add_distrib,xx,yy,S]
    rw [coord_left ha hb hax,coord_right ha hb hby,sum_sqEntries,coords_frob ha hb]
    unfold score
    ring
  have h3 : (∑ i, (xx i * yy i) * sqEntries S i) ≤ (score Y u v)^2 := by
    rw [coord_both ha hb hax hby]
    exact hq
  have hL : 1/2 ≤ 1-T*c^2 := by nlinarith
  have hh := array_budget xx yy (sqEntries S) (sqEntries R) (realEntries R S)
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) (realEntries_le R S)
    (fun i => hx i.1) (fun i => hy i.2) hT hg hg' hL rfl htg h1 hlow
    (score_upper hu hv) h2 h3
  unfold R S xx yy at hh
  rwa [coord_pair ha hb, sum_sqEntries, coords_frob ha hb,coord_left ha hb hax,
    coord_right ha hb hby] at hh

theorem mixed_cross (X : SqM I) (P₀ P₁ : Matrix I J ℂ) (V₀ V₁ : Matrix I K ℂ)
    (h0 : ‖P₀‖^2+‖V₀‖^2=1) (h1 : ‖P₁‖^2+‖V₁‖^2=1)
    {u v : I → ℂ} (hu : sqLen u ≤ 1) (hv : sqLen v ≤ 1)
    {a b r c : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) (hs : a+b+r ≤ 2)
    (hc : c^2 ≤ 1) (hlow : 3*c^2/4 ≤ score (P₀*P₁ᴴ+V₁*V₀ᴴ) u v) :
    (X*(P₀*P₁ᴴ+V₁*V₀ᴴ)ᴴ).trace.re^2 ≤ (1-theta a b*c^2)*‖X‖^2 +
      gamma a b*(sqLen (Xᴴ *ᵥ u)+sqLen (X *ᵥ v)) := by
  obtain ⟨hT,ht,hg,hg',htg⟩ := angle_parameters ha hb hr hs
  exact matrix_cross _ _ hu hv (mixed_norm P₀ P₁ V₀ V₁ h0 h1)
    (mixed_mark P₀ P₁ V₀ V₁ h0 h1 hu hv) hT ht hg hg' htg hlow hc

#print axioms matrix_cross
#print axioms mixed_cross
end Qutrit.U117
