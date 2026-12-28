import Tangent

/-! A common mixing parameter for both active kernel forms.
This elementary two-functional separation avoids invoking SDP strong duality. -/
noncomputable section
open Set
namespace Qutrit

abbrev Row := Spec →ₗ[ℝ] ℝ

theorem Allowed.mix {x d e : Spec} (hd : Allowed x d) (he : Allowed x e)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : Allowed x (s • d + t • e) := by
  intro i hi
  have h : gap (s • d + t • e) i = s * gap d i + t * gap e i := by
    simp [gap]; ring
  rw [h]
  exact add_nonneg (mul_nonneg hs (hd i hi)) (mul_nonneg ht (he i hi))

theorem mix_parameter {x : Spec} (a b : Row)
    (h : ∀ d, Allowed x d → a d ≤ 0 ∨ b d ≤ 0) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∀ d, Allowed x d → (1-t)*a d + t*b d ≤ 0 := by
  let L : Set ℝ := insert 0 {r | ∃ d, Allowed x d ∧ 0 < a d ∧ r = a d / (a d - b d)}
  have h0 : 0 ∈ L := Or.inl rfl
  have h1 : ∀ r ∈ L, r ≤ 1 := by
    rintro r (rfl|⟨d,hd,ha,rfl⟩)
    · norm_num
    · have hb := (h d hd).resolve_left ha.not_ge
      rw [div_le_iff₀ (by linarith : 0 < a d - b d)]
      linarith
  have hbb : BddAbove L := ⟨1, h1⟩
  let t := sSup L
  have ht : 0 ≤ t := le_csSup hbb h0
  have ht1 : t ≤ 1 := csSup_le ⟨0,h0⟩ fun _ => h1 _
  refine ⟨t, ⟨ht,ht1⟩, ?_⟩
  intro d hd
  rcases le_or_gt (a d) 0 with ha|ha
  · rcases le_or_gt (b d) 0 with hb|hb
    · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1) ha)
        (mul_nonpos_of_nonneg_of_nonpos ht hb)
    have hdiff : 0 < b d - a d := by linarith
    have hu : t ≤ -a d / (b d - a d) := by
      apply csSup_le ⟨0,h0⟩
      rintro r (rfl|⟨e,he,hp,rfl⟩)
      · exact div_nonneg (neg_nonneg.mpr ha) hdiff.le
      have hn := (h e he).resolve_left hp.not_ge
      have hde : 0 < a e - b e := by linarith
      rw [div_le_div_iff₀ hde hdiff]
      have hmix := h _ (he.mix hd hdiff.le hde.le)
      simp only [map_add, map_smul, smul_eq_mul] at hmix
      rcases hmix with hmix|hmix <;> linarith
    have := (le_div_iff₀ hdiff).mp hu
    linarith
  · have hb := (h d hd).resolve_left ha.not_ge
    have hl : a d / (a d - b d) ≤ t := le_csSup hbb (.inr ⟨d,hd,ha,rfl⟩)
    have := (div_le_iff₀ (by linarith : 0 < a d - b d)).mp hl
    linarith

def cost (w : Spec) : Row where
  toFun d := price d w
  map_add' d e := by simp [price, add_mul, Finset.sum_add_distrib]
  map_smul' t d := price_scale d w t

def oneStep (d : Spec) (r : ℝ) : Spec := fun i => d i - r

theorem price_oneStep {w : Spec} (hw : total w = 1) (d : Spec) (r : ℝ) :
    price (oneStep d r) w = price d w - r := by
  unfold total at hw
  simp [oneStep,price,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,hw]

theorem allowed_oneStep {x d : Spec} (hd : Allowed x d) (r : ℝ) : Allowed x (oneStep d r) := by
  intro i hi
  simpa [gap,oneStep] using hd i hi

#print axioms mix_parameter
end Qutrit
