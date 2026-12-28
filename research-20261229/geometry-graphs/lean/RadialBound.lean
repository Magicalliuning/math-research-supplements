import RadialWeights

/-! The nine triangles support the required linear identity on the
whole atom. Together with the marginal identities this is a dual test. -/
noncomputable section
open Set MeasureTheory SquareFan
namespace RadialTriangle

def ok (x y z : ℝ) := 0 ≤ x ∧ y ≤ 5 ∧ 0 ≤ z ∧ z ≤ 2 ∧ x+z=y

variable {f g : ℝ → ℝ} {m : ℝ}

lemma valid (a b c d e h i j k u v w : ℝ)
    (h₁ : ok a d i) (h₂ : ok b e j) (h₃ : ok c h k)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (he : u+v+w=1) :
    ok (a*u+b*v+c*w) (d*u+e*v+h*w) (i*u+j*v+k*w) := by
  obtain ⟨ha,hd,hi,hi',rfl⟩ := h₁
  obtain ⟨hb,he',hj,hj',rfl⟩ := h₂
  obtain ⟨hc,hh,hk,hk',rfl⟩ := h₃
  refine ⟨by positivity,?_,by positivity,?_,by ring⟩
  · linarith only [he,mul_le_mul_of_nonneg_right hd hu,
      mul_le_mul_of_nonneg_right he' hv,mul_le_mul_of_nonneg_right hh hw]
  · linarith only [he,mul_le_mul_of_nonneg_right hi' hu,
      mul_le_mul_of_nonneg_right hj' hv,mul_le_mul_of_nonneg_right hk' hw]

lemma atom_bound (hf : Continuous f) (hg : Continuous g)
    (H : ∀ x y z, ok x y z → m ≤ f x + f y + g z)
    (a b c d e h i j k : ℝ) (h₁ : ok a d i) (h₂ : ok b e j) (h₃ : ok c h k) :
    m ≤ avg f a b c + avg f d e h + avg g i j k := by
  let P := fun (F : ℝ → ℝ) (x y z : ℝ) => fun r s t => F (x*r+y*s+z*t)
  have reg (F : ℝ → ℝ) (hF : Continuous F) (x y z) : Reg3 (P F x y z) := by
    unfold Reg3 P
    fun_prop
  have hh : Reg3 (fun r s t => P f a b c r s t + P f d e h r s t) :=
    (reg f hf _ _ _).add (reg f hf _ _ _)
  change m ≤ tri (P f a b c) + tri (P f d e h) + tri (P g i j k)
  rw [← tri_const m,← tri_add (reg f hf a b c) (reg f hf d e h),
    ← tri_add hh (reg g hg i j k)]
  apply tri_mono continuous_const (hh.add (reg g hg _ _ _))
  intro u v w hu hv hw he
  exact H _ _ _ (valid _ _ _ _ _ _ _ _ _ u v w h₁ h₂ h₃ hu hv hw he)

set_option maxHeartbeats 1450000 in
theorem radius_bound (hf : Continuous f) (hg : Continuous g)
    (H : ∀ x y z, ok x y z → m ≤ f x + f y + g z) :
    m ≤ 2*avg f 5 5 0 + avg g 2 2 0 := by
  have r := atom_bound hf hg H
  have h₁ := r 0 2 3 0 4 5 0 2 2 (by norm_num [ok]) (by norm_num [ok]) (by norm_num [ok])
  have h₂ := r 0 2 2 1 4 4 1 2 2 (by norm_num [ok]) (by norm_num [ok]) (by norm_num [ok])
  have h₃ := r 0 1 3 2 2 5 2 1 2 (by norm_num [ok]) (by norm_num [ok]) (by norm_num [ok])
  have h₄ := r 0 3 4 2 5 5 2 2 1 (by norm_num [ok]) (by norm_num [ok]) (by norm_num [ok])
  have h₅ := r 1 2 3 1 4 5 0 2 2 (by norm_num [ok]) (by norm_num [ok]) (by norm_num [ok])
  have h₆ := r 1 4 4 3 5 5 2 1 1 (by norm_num [ok]) (by norm_num [ok]) (by norm_num [ok])
  have h₇ := r 2 4 5 3 5 5 1 1 0 (by norm_num [ok]) (by norm_num [ok]) (by norm_num [ok])
  have h₈ := r 2 2 5 4 4 5 2 2 0 (by norm_num [ok]) (by norm_num [ok]) (by norm_num [ok])
  have h₉ := r 2 4 5 4 5 5 2 1 0 (by norm_num [ok]) (by norm_num [ok]) (by norm_num [ok])
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,two_marginals hf,one_marginal hg]

#print axioms atom_bound
#print axioms radius_bound
end RadialTriangle
