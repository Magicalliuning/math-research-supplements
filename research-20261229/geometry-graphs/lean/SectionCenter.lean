import SectionEnd

/-! The covariance off the diagonal forces both sides of a chord to
retain height near the centre. We use a supporting line at t = 1/2. -/
noncomputable section
open Set MeasureTheory
namespace FourSection

def moment (w : ℝ → ℝ) (j : ℕ) := ∫ t in (0:ℝ)..1, t^j*w t
def loss (w G : ℝ → ℝ) := ∫ t in (0:ℝ)..1, t*w t*G t

lemma supporting {G : ℝ → ℝ} (hc : ConvexOn ℝ (Icc 0 1) G)
    (h₀ : G 0 = 0) :
    ∃ m : ℝ, 2*G (1/2) ≤ m ∧ ∀ t ∈ Icc (0:ℝ) 1, m*(t-1/2)+G (1/2) ≤ G t := by
  let A := (fun x => (G (1/2) - G x)/(1/2-x)) '' Ico (0:ℝ) (1/2)
  let B := (fun x => (G x - G (1/2))/(x-1/2)) '' Ioc (1/2:ℝ) 1
  have ha : A.Nonempty := ⟨_,0,⟨le_rfl,by norm_num⟩,rfl⟩
  have hb : B.Nonempty := ⟨_,1,⟨by norm_num,le_rfl⟩,rfl⟩
  have hab : ∀ a ∈ A, ∀ b ∈ B, a ≤ b := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact hc.slope_mono_adjacent ⟨hx.1,by linarith [hx.2]⟩ ⟨by linarith [hy.1],hy.2⟩ hx.2 hy.1
  obtain ⟨m,h₁,h₂⟩ := exists_between_of_forall_le ha hb hab
  refine ⟨m,?_,?_⟩
  · have h : (G (1/2)-G 0)/(1/2-0) ≤ m := h₁ ⟨0,⟨le_rfl,by norm_num⟩,rfl⟩
    rw [h₀,sub_zero,sub_zero] at h
    linarith
  intro t ht
  rcases lt_trichotomy t (1/2) with h|h|h
  · have hv : (G (1/2)-G t)/(1/2-t) ≤ m := h₁ ⟨t,⟨ht.1,h⟩,rfl⟩
    rw [div_le_iff₀ (by linarith : 0 < 1/2-t)] at hv
    linarith
  · rw [h,sub_self,mul_zero,zero_add]
  have hv : m ≤ (G t-G (1/2))/(t-1/2) := h₂ ⟨t,⟨h,ht.2⟩,rfl⟩
  rw [le_div_iff₀ (by linarith : 0 < t-1/2)] at hv
  linarith

lemma support_integral {w G : ℝ → ℝ} (hw : Continuous w)
    (hn : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ w t) (hg : Continuous G)
    (hc : ConvexOn ℝ (Icc 0 1) G) (h₀ : G 0 = 0)
    (hm : moment w 1 ≤ 2*moment w 2) :
    2*G (1/2)*moment w 2 ≤ loss w G := by
  obtain ⟨m,hm',he⟩ := supporting hc h₀
  have hi : (∫ t in (0:ℝ)..1, m*(t^2*w t) + (G (1/2)-m/2)*(t^1*w t)) ≤ loss w G := by
    apply intervalIntegral.integral_mono_on zero_le_one
      ((show Continuous fun t => m*(t^2*w t) + (G (1/2)-m/2)*(t^1*w t) by fun_prop).intervalIntegrable _ _)
      ((show Continuous fun t => t*w t*G t by fun_prop).intervalIntegrable _ _)
    intro t ht
    linarith only [mul_le_mul_of_nonneg_left (he t ht) (mul_nonneg ht.1 (hn _ ht))]
  rw [intervalIntegral.integral_add
    ((show Continuous fun t => m*(t^2*w t) by fun_prop).intervalIntegrable _ _)
    ((show Continuous fun t => (G (1/2)-m/2)*(t^1*w t) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hi
  change m*moment w 2+(G (1/2)-m/2)*moment w 1 ≤ loss w G at hi
  linarith only [hi,mul_nonneg (sub_nonneg.mpr hm') (sub_nonneg.mpr hm)]

lemma loss_le {w δ : ℝ → ℝ} (hw : Continuous w)
    (hu : ∀ t ∈ Icc (0:ℝ) 1, w t ≤ 1) (hd : Defect δ) :
    loss w δ ≤ 4 * cost δ 1 := by
  have hc := hd.cont
  refine le_trans ?_ hd.weight
  apply intervalIntegral.integral_mono_on zero_le_one
    ((show Continuous fun t => t*w t*δ t by fun_prop).intervalIntegrable _ _)
    ((show Continuous fun t => t*δ t by fun_prop).intervalIntegrable _ _)
  intro t ht
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ht.1 (hu t ht)) (hd.nn t ht)

theorem center {u : ℝ} {w δ G : ℝ → ℝ} (hw : Continuous w)
    (hn : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ w t) (hu : ∀ t ∈ Icc (0:ℝ) 1, w t ≤ 1)
    (hd : Defect δ) (heq : cost δ 1 = u*moment w 2)
    (hm : moment w 1 ≤ 2*moment w 2) (hp : 0 < moment w 2)
    (hg : Continuous G) (hc : ConvexOn ℝ (Icc 0 1) G) (h₀ : G 0 = 0)
    (hoff : loss w G = loss w δ) :
    G (1/2) ≤ 2*u := by
  have hi := support_integral hw hn hg hc h₀ hm
  have hj := loss_le hw hu hd
  rw [heq] at hj
  rw [hoff] at hi
  apply le_of_mul_le_mul_right _ hp
  linarith

#print axioms support_integral
#print axioms center
end FourSection
