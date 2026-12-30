import TriSwap

/-! Elementary integration over the uniform barycentric coordinates of a triangle. -/
noncomputable section
open MeasureTheory Set
namespace SquareFan

abbrev Func3 := ℝ → ℝ → ℝ → ℝ
abbrev Reg3 (f : Func3) : Prop :=
  Continuous (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)

def tri (f : Func3) : ℝ :=
  2 * ∫ s in (0:ℝ)..1, ∫ r in (0:ℝ)..s, f r (s-r) (1-s)

variable {f g : Func3}

lemma tri_cont (hf : Reg3 f) :
    Continuous (fun s : ℝ => ∫ r in (0:ℝ)..s, f r (s-r) (1-s)) :=
  continuous_segment _ (hf.comp (show Continuous
    (fun p : ℝ × ℝ => (p.2,p.1-p.2,1-p.1)) by fun_prop)) _ continuous_id

lemma tri_add (hf : Reg3 f) (hg : Reg3 g) :
    tri (fun a b c => f a b c + g a b c) = tri f + tri g := by
  unfold tri
  rw [← mul_add,← intervalIntegral.integral_add
    ((tri_cont hf).intervalIntegrable _ _) ((tri_cont hg).intervalIntegrable _ _)]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  have h (F : Func3) (hF : Reg3 F) :
      Continuous (fun r : ℝ => F r (s-r) (1-s)) :=
    hF.comp (show Continuous (fun r : ℝ => (r,s-r,1-s)) by fun_prop)
  exact intervalIntegral.integral_add ((h f hf).intervalIntegrable _ _)
    ((h g hg).intervalIntegrable _ _)

lemma tri_mul (k : ℝ) (f : Func3) :
    tri (fun a b c => k * f a b c) = k * tri f := by
  simp only [tri,intervalIntegral.integral_const_mul]
  ring

lemma tri_const (k : ℝ) : tri (fun _ _ _ => k) = k := by
  have h := swap_lower (r := 1) (by norm_num) (fun _ _ => k) continuous_const
  have hk : Continuous (fun y : ℝ => (1-y)*k) := by fun_prop
  have hs : Continuous (fun y : ℝ => y*k) := by fun_prop
  simp only [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at h
  have hv := intervalIntegral.integral_add (hs.intervalIntegrable (μ := volume) 0 1)
    (hk.intervalIntegrable _ _)
  simp_rw [show ∀ x : ℝ, x*k+(1-x)*k=k from fun _ => by ring] at hv
  simp only [tri,intervalIntegral.integral_const,smul_eq_mul,sub_zero,one_mul] at hv ⊢
  linarith only [h,hv]

lemma tri_mono (hf : Reg3 f) (hg : Reg3 g)
    (h : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a+b+c=1 → f a b c ≤ g a b c) :
    tri f ≤ tri g := by
  unfold tri
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply intervalIntegral.integral_mono_on (by norm_num)
    ((tri_cont hf).intervalIntegrable _ _) ((tri_cont hg).intervalIntegrable _ _)
  intro s hs
  have hc (F : Func3) (hF : Reg3 F) :
      Continuous (fun r : ℝ => F r (s-r) (1-s)) :=
    hF.comp (show Continuous (fun r : ℝ => (r,s-r,1-s)) by fun_prop)
  apply intervalIntegral.integral_mono_on hs.1
    ((hc f hf).intervalIntegrable _ _) ((hc g hg).intervalIntegrable _ _)
  intro r hr
  exact h _ _ _ hr.1 (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hs.2) (by ring)

lemma tri_congr (h : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a+b+c=1 →
      f a b c = g a b c) :
    tri f = tri g := by
  unfold tri
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hs
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hs.1] at hr
  exact h _ _ _ hr.1 (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hs.2) (by ring)

theorem tri_swap (f : Func3) : tri (fun u v w => f v u w) = tri f := by
  unfold tri
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  simpa using intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := s)
    (fun r => f r (s-r) (1-s)) s

theorem tri_back (hf : Reg3 f) : tri (fun u v w => f u w v) = tri f := by
  have h₁ := swap_lower (r := 1) (by norm_num) (fun s r => f r (1-s) (s-r))
    (hf.comp (show Continuous (fun p : ℝ × ℝ => (p.2,1-p.1,p.1-p.2)) by fun_prop))
  have h₂ := swap_lower (r := 1) (by norm_num) (fun s r => f r (s-r) (1-s))
    (hf.comp (show Continuous (fun p : ℝ × ℝ => (p.2,p.1-p.2,1-p.1)) by fun_prop))
  unfold tri
  rw [h₁,h₂]
  congr 1
  apply intervalIntegral.integral_congr
  intro r _
  have h := intervalIntegral.integral_comp_sub_left (a := r) (b := (1:ℝ))
    (fun s => f r (s-r) (1-s)) (1+r)
  simpa only [show 1+r-1=r by ring,show 1+r-r=1 by ring,
    show ∀ s : ℝ, 1+r-s-r=1-s from fun _ => by ring,
    show ∀ s : ℝ, 1-(1+r-s)=s-r from fun _ => by ring] using h

theorem tri_cycle (hf : Reg3 f) : tri (fun u v w => f v w u) = tri f :=
  (tri_swap (fun u v w => f u w v)).trans (tri_back hf)

theorem tri_inv (hf : Reg3 f) : tri (fun u v w => f w u v) = tri f := by
  have ht : Reg3 (fun u v w => f v u w) :=
    hf.comp (show Continuous (fun p : ℝ × ℝ × ℝ => (p.2.1,p.1,p.2.2)) by fun_prop)
  exact (tri_back ht).trans (tri_swap f)

#print axioms tri_swap
#print axioms tri_back
#print axioms tri_const
end SquareFan
