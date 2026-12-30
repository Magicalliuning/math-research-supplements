import Contraction

/-! Elimination of the remaining mixed-angle premise in the complex
matrix inequality. Follows Li–Wang U117, equations (12)–(16). -/
noncomputable section
open Matrix WithLp
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius InnerProductSpace ComplexConjugate Real
namespace Qutrit.U117
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def lossLeft (Y : SqM I) (u : I → ℂ) := 1-‖Y‖^2+sqLen (Yᴴ *ᵥ u)

theorem overlapGap_symm (u v : I → ℂ) : overlapGap u v = overlapGap v u := by
  unfold overlapGap
  rw [star_dotProduct u v,norm_star,mul_comm]

theorem overlapGap_le {u v : I → ℂ} (hu : sqLen u ≤ 1) (hv : sqLen v ≤ 1) :
    overlapGap u v ≤ ‖star u ⬝ᵥ v‖ ∧ overlapGap u v ^ 2 ≤ 1 := by
  have h : overlapGap u v ≤ ‖star u ⬝ᵥ v‖ :=
    max_le (norm_nonneg _) (sub_le_self _ (Real.sqrt_nonneg _))
  exact ⟨h,(pow_le_pow_left₀ (le_max_left _ _) h _).trans ((dot_sq_le u v).trans
    ((mul_le_of_le_one_left (sqLen_nn _) hu).trans hv))⟩

theorem one_side {P₀ P₁ : Matrix I J ℂ} {V₀ V₁ : Matrix I K ℂ} {u v : I → ℂ}
    (h0 : Dom P₀ V₀ u) (h1 : Dom P₁ V₁ v) :
    let Y := P₀*P₁ᴴ+V₁*V₀ᴴ
    let l := lossLeft Y u
    0 ≤ l ∧ 2*overlapGap u v ^ 2-1 ≤ l ∧
    sqLen (P₀ᴴ *ᵥ u) + sqLen (V₁ᴴ *ᵥ u) + (max 0 (‖P₁‖-√(missing u)))^2 ≤
      2 * (1-√(1-l)) := by
  classical
  intro Y l
  obtain ⟨D,hs,hd⟩ := factor_mark h0.len
  let A := min ‖D*P₀‖ (√(missing u))
  let B := ‖D*V₁‖
  have hm : 0 ≤ missing u := sub_nonneg.mpr h0.len
  have ha : 0 ≤ A := le_min (norm_nonneg _) (Real.sqrt_nonneg _)
  have hap : A^2 ≤ ‖P₀‖^2-sqLen (P₀ᴴ *ᵥ u) := by
    rw [← reduced_norm hd]
    exact pow_le_pow_left₀ ha (min_le_left _ _) _
  have ham : A ≤ √(missing u) := min_le_right _ _
  have hb : B^2 = ‖V₁‖^2-sqLen (V₁ᴴ *ᵥ u) := reduced_norm hd _
  have hly : 1-l = ‖D*Y‖^2 := by rw [reduced_norm hd]; unfold l lossLeft; ring
  have hc : √(1-l) ≤ A * ‖P₁‖ + ‖V₀‖ * B := by
    rw [hly,Real.sqrt_sq (norm_nonneg _)]
    unfold Y
    rw [Matrix.mul_add, ← Matrix.mul_assoc,← Matrix.mul_assoc D V₁]
    refine (norm_add_le _ _).trans (add_le_add (h0.contract hs hd P₁) ?_)
    simpa only [B,mul_comm, frobenius_norm_conjTranspose] using frobenius_norm_mul (D*V₁) V₀ᴴ
  have hl : 0 ≤ l := add_nonneg
    (sub_nonneg.mpr (mixed_norm _ _ _ _ h0.sum h1.sum)) (sqLen_nn _)
  have hl1 : l ≤ 1 := by linarith [sq_nonneg ‖D*Y‖]
  have hρ : ‖star u ⬝ᵥ v‖^2 ≤ ‖P₁‖^2*(1-missing u) + sqLen (V₁ᴴ *ᵥ u) := by
    rw [star_dotProduct u v,norm_star,missing,sub_sub_cancel]
    refine (h1.bounds u).1.trans (add_le_add_left ?_ _)
    simpa only [frobenius_norm_conjTranspose] using sqLen_mul P₁ᴴ u
  have hγ := pow_le_pow_left₀ (show 0 ≤ overlapGap u v from le_max_left _ _)
    (overlapGap_le h0.len h1.len).1 2
  have hA := pow_le_pow_left₀ ha ham 2
  rw [Real.sq_sqrt hm] at hA
  have hV : ‖V₀‖^2 ≤ 1 := by linarith [h0.sum,sq_nonneg ‖P₀‖]
  exact ⟨hl,rough_angle hV h1.sum hA hb hc hl1 hρ hγ,
    contracted_budget h0.sum h1.sum hap ham hb hc⟩

theorem ordered_lower {P₀ P₁ : Matrix I J ℂ} {V₀ V₁ : Matrix I K ℂ} {u v : I → ℂ}
    (h0 : Dom P₀ V₀ u) (h1 : Dom P₁ V₁ v) (hv : sqLen v ≤ sqLen u) :
    3*overlapGap u v ^ 2/4 ≤ score (P₀*P₁ᴴ+V₁*V₀ᴴ) u v := by
  let Y := P₀*P₁ᴴ+V₁*V₀ᴴ
  have he : Yᴴ = P₁*P₀ᴴ+V₀*V₁ᴴ := by simp [Y]
  obtain ⟨hl,hll,hx⟩ := one_side h0 h1
  have right := one_side h1 h0
  dsimp only at right
  rw [← he,overlapGap_symm v u] at right
  obtain ⟨hh,hhh,hy⟩ := right
  have hc := projections h0 h1 hv
  have hm : lossLeft Y u + lossLeft Yᴴ v = 2*score Y u v := by
    simp only [lossLeft,score,conjTranspose_conjTranspose,frobenius_norm_conjTranspose]
    ring
  exact mixed_angle hl hh hll hhh hx hy (by linarith [sq_nonneg (max 0 (‖P₀‖-√(missing v)))]) hm

theorem mixed_lower {P₀ P₁ : Matrix I J ℂ} {V₀ V₁ : Matrix I K ℂ} {u v : I → ℂ}
    (h0 : Dom P₀ V₀ u) (h1 : Dom P₁ V₁ v) :
    3*overlapGap u v ^ 2/4 ≤ score (P₀*P₁ᴴ+V₁*V₀ᴴ) u v := by
  rcases le_total (sqLen v) (sqLen u) with h|h
  · exact ordered_lower h0 h1 h
  have hh := ordered_lower h1 h0 h
  let Y := P₀*P₁ᴴ+V₁*V₀ᴴ
  have he : Yᴴ = P₁*P₀ᴴ+V₀*V₁ᴴ := by simp [Y]
  rw [← he,overlapGap_symm v u] at hh
  unfold score at hh
  rw [frobenius_norm_conjTranspose,conjTranspose_conjTranspose,add_comm (sqLen _)] at hh
  exact hh

#print axioms mixed_lower
end Qutrit.U117

namespace Qutrit.U117
open Matrix WithLp
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius InnerProductSpace ComplexConjugate Real
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

/-- All estimates for the marked test are now consequences of Dom. -/
theorem dominated_cross (X : SqM I)
    {P₀ P₁ : Matrix I J ℂ} {V₀ V₁ : Matrix I K ℂ} {u v : I → ℂ}
    (h0 : Dom P₀ V₀ u) (h1 : Dom P₁ V₁ v)
    {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) (hs : a+b+r ≤ 2) :
    (X*(P₀*P₁ᴴ+V₁*V₀ᴴ)ᴴ).trace.re^2 ≤ (1-theta a b*overlapGap u v^2)*‖X‖^2 +
      gamma a b*(sqLen (Xᴴ *ᵥ u)+sqLen (X *ᵥ v)) :=
  mixed_cross X P₀ P₁ V₀ V₁ h0.sum h1.sum h0.len h1.len ha hb hr hs
    (overlapGap_le h0.len h1.len).2 (mixed_lower h0 h1)

theorem corr_gap (u v : I → ℂ) :
    corr (toLp 2 u : EuclideanSpace ℂ I) (toLp 2 v) = overlapGap u v := by
  unfold corr overlapGap missing sqLen
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]

theorem angle_from_marks {u v : I → ℂ} (hu : sqLen u ≤ 1) (hv : sqLen v ≤ 1)
    {z : I → ℂ} (hz : sqLen z = 1) :
    ‖star z ⬝ᵥ u‖^2 * ‖star z ⬝ᵥ v‖^2 ≤
      (overlapGap u v + √(1-‖star z ⬝ᵥ u‖^2)*√(1-‖star z ⬝ᵥ v‖^2))^2 := by
  have hzn : ‖(toLp 2 z : EuclideanSpace ℂ I)‖ = 1 := by
    unfold sqLen at hz
    nlinarith [norm_nonneg (toLp 2 z)]
  have he := correlation_geo hzn (v := (toLp 2 u : EuclideanSpace ℂ I)) (w := toLp 2 v)
    (le_of_sq_le_sq (by rw [one_pow]; exact hu) zero_le_one)
    (le_of_sq_le_sq (by rw [one_pow]; exact hv) zero_le_one)
  rw [corr_gap,EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm _ (star _),dotProduct_comm _ (star _)] at he
  exact he

theorem joint_payment {L : Type} [Fintype L]
    {P₀ P₁ : Matrix I J ℂ} {V₀ V₁ : Matrix I K ℂ} {u v : I → ℂ}
    (h0 : Dom P₀ V₀ u) (h1 : Dom P₁ V₁ v)
    (F₀ F₁ : Matrix I L ℂ) {z : I → ℂ} (hz : sqLen z = 1)
    {a b r U : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hab : b ≤ a)
    (hs : a+b+r ≤ 2) (hU : U^2 = 4-(a+b+r)^2)
    (hF₀ : ‖F₀‖^2 ≤ U+a) (hF₁ : ‖F₁‖^2 ≤ U+b)
    (hX : ‖F₀*F₁ᴴ‖^2 ≤ D a b r) :
    ((F₀*F₁ᴴ)*(P₀*P₁ᴴ+V₁*V₀ᴴ)ᴴ).trace.re^2 ≤
    (1-r*a*‖star z ⬝ᵥ u‖^2 + sqLen (F₀ᴴ *ᵥ u)) *
    (1-r*b*‖star z ⬝ᵥ v‖^2 + sqLen (F₁ᴴ *ᵥ v)) := by
  have hl : ‖star z ⬝ᵥ u‖^2 ≤ 1 := (dot_sq_le z u).trans (by rw [hz, one_mul]; exact h0.len)
  have hm : ‖star z ⬝ᵥ v‖^2 ≤ 1 := (dot_sq_le z v).trans (by rw [hz, one_mul]; exact h1.len)
  refine cross_scalar ha hb hr hab hs hU hl hm (sq_nonneg _) (overlapGap_le h0.len h1.len).2
    (angle_from_marks h0.len h1.len hz) (sqLen_nn _) (sqLen_nn _) hX ?_ ?_
    (dominated_cross _ h0 h1 ha hb hr.le hs)
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,← mulVec_mulVec]
    exact (sqLen_mul _ _).trans (mul_le_mul_of_nonneg_right hF₁ (sqLen_nn _))
  · rw [← mulVec_mulVec]
    exact (sqLen_mul _ _).trans (mul_le_mul_of_nonneg_right hF₀ (sqLen_nn _))

#print axioms dominated_cross
#print axioms joint_payment
end Qutrit.U117
