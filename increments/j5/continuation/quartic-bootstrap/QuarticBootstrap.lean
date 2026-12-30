import FourthPeak

/-! The two end-arc inequalities bound both sides of the spectrum
after the largest entry is removed. A fourth-moment comparison can
then be iterated using a common product-vector lower bound. -/
noncomputable section
namespace Qutrit.WideResidual

def radius : ℝ := 121/100
def quartic (m : ℝ) := m^4+(radius-m)^2*(1-m^2)
def lower4 (z P : ℝ) := 10*P^2/9 + 9/8*(z^2-P/9)^2 - 2*(1-P)^2

theorem quartic_mono {x y : ℝ} (hx : 7/10 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    quartic x ≤ quartic y := by
  have h : 0 ≤ 2*radius*(x^2+x*y+y^2-1) - (radius^2-1)*(x+y) := by
    unfold radius
    have h₁ : 49/100 ≤ x^2 := by nlinarith
    have h₂ : x^2 ≤ x*y := by nlinarith
    have h₃ : x*y ≤ y^2 := by nlinarith
    linarith only [h₁,h₂,h₃,hxy,hy]
  unfold quartic
  linear_combination mul_nonneg (sub_nonneg.mpr hxy) h

theorem quartic_upper {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → ℝ} {k : ι}
    (hmax : ∀ i, w i ≤ w k) (hmin : ∀ i, -(1/2) ≤ w i)
    (hcap : ∀ i, i ≠ k → |w i| ≤ radius-w k) (hp : (∑ i, w i^2) ≤ 1)
    {r : ℝ} (hr : 847/1000 ≤ r) (hr' : r ≤ 1) (hk : w k ≤ r) :
    (∑ i, w i^4) ≤ quartic r := by
  rcases le_total (w k) (7/10) with hh|hh
  · have h₀ : 49/100 ≤ quartic (847/1000) := by norm_num [quartic,radius]
    apply le_trans _ (h₀.trans (quartic_mono (by norm_num) hr hr'))
    apply fourth_upper w (by norm_num) _ hp
    intro i
    nlinarith [hmin i,hmax i]
  apply le_trans _ (quartic_mono hh hk hr')
  let c := (radius-w k)^2
  have h (i : ι) : w i^4 ≤ c*w i^2 + if i = k then w k^4-c*w k^2 else 0 := by
    by_cases he : i = k
    · rw [he,if_pos rfl]; exact le_of_eq (by ring)
    rw [if_neg he,add_zero]
    have hl := pow_le_pow_left₀ (abs_nonneg (w i)) (hcap i he) 2
    rw [sq_abs] at hl
    change w i ^ 2 ≤ c at hl
    linear_combination mul_le_mul_of_nonneg_right hl (sq_nonneg (w i))
  have h₁ := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_ite_eq',if_pos (Finset.mem_univ _)] at h₁
  change _ ≤ w k ^ 4 + c*(1-w k ^ 2)
  have h₀ : 0 ≤ c := sq_nonneg _
  linarith only [h₁,mul_le_of_le_one_right h₀ hp]

theorem lower_base {P : ℝ} (h : 999/1000 ≤ P) (h' : P ≤ 1) :
    1108/1000 ≤ 10*P^2/9-2*(1-P)^2 := by
  have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 999/1000) h 2
  have h₂ := pow_le_pow_left₀ (sub_nonneg.mpr h') (show 1-P ≤ 1/1000 by linarith) 2
  linarith only [h₁,h₂]

theorem first_jump {P L F : ℝ} (hp : 999/1000 ≤ P) (hp' : P ≤ 1)
    (hf : 10*P^2/9-2*(1-P)^2 ≤ F) (h : L ≤ 847/1000 → F ≤ 2*quartic (847/1000)) :
    847/1000 < L := by
  by_contra! hn
  have ht := ((lower_base hp hp').trans hf).trans (h hn)
  norm_num [quartic,radius] at ht

theorem lower_gain {P z : ℝ} (hp : 999/1000 ≤ P) (hp' : P ≤ 1) (hz : 1/2 ≤ z) :
    1108/1000 + 9/8*(z^2-1/9)^2 ≤ lower4 z P := by
  have hh := pow_le_pow_left₀ (show 0 ≤ z^2-1/9 by nlinarith)
    (show z^2-1/9 ≤ z^2-P/9 by linarith) 2
  unfold lower4
  linarith only [lower_base hp hp',hh]

/-- Here F is a joint fourth moment, L the larger of the two largest
eigenvalues, and M the largest eigenvalue on a specified side. -/
theorem second_jump {P F L M : ℝ} (hp : 999/1000 ≤ P) (hp' : P ≤ 1)
    (hl : 847/1000 < L)
    (hu : ∀ r : ℝ, 847/1000 ≤ r → r ≤ 1 → L ≤ r → F ≤ 2*quartic r)
    (hz : ∀ z : ℝ, 1/2 ≤ z → z ≤ L-72/1000 → lower4 z P ≤ F ∧ z ≤ M) :
    92/100 < L ∧ 847/1000 < M := by
  have h₁ : 9/10 < L := by
    by_contra! hn
    have h := (((lower_gain hp hp' (by norm_num : (1/2:ℝ) ≤ 775/1000)).trans
      (hz _ (by norm_num) (by linarith)).1).trans (hu _ (by norm_num) (by norm_num) hn))
    norm_num [quartic,radius] at h
  have h₂ : 92/100 < L := by
    by_contra! hn
    have h := (((lower_gain hp hp' (by norm_num : (1/2:ℝ) ≤ 828/1000)).trans
      (hz _ (by norm_num) (by linarith)).1).trans (hu _ (by norm_num) (by norm_num) hn))
    norm_num [quartic,radius] at h
  exact ⟨h₂,lt_of_lt_of_le (by norm_num : (847/1000:ℝ) < 848/1000)
    (hz _ (by norm_num) (by linarith)).2⟩

theorem peak_alternative {P M : ℝ} (hp : 999/1000 ≤ P) (hm : 847/1000 < M)
    (hd : P-M^2 ≤ 12*(1-M)^2) : 12/13 < M := by
  by_contra! hn
  have h := mul_nonneg (sub_nonneg.mpr hm.le) (sub_nonneg.mpr hn)
  linarith only [hp,hd,h,hn,hm]

#print axioms quartic_mono
#print axioms quartic_upper
#print axioms first_jump
#print axioms second_jump
#print axioms peak_alternative
end Qutrit.WideResidual
