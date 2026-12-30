import PowerInfluence

/-! A family of affine majorants in the conditional mean and number
of remaining bits, suitable for exponential rather than quadratic cost. -/
noncomputable section
open Finset FairCube Real
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower

lemma exp_pair {v z : ℝ} (hv : 2*v^2 ≤ z) (hz : z ≤ 1/2) :
    exp v + exp (-v) ≤ 2*exp z := by
  have side (x : ℝ) (h : 2*x^2 ≤ z) : exp x ≤ (1+x)*exp z := by
    have hx : -(1/2) ≤ x := by nlinarith only [h,hz]
    have h₁ : 1 ≤ (1+x)*exp (z-x) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by linarith : 0 ≤ 1+x))
      linarith only [mul_nonneg (sq_nonneg x) (show 0 ≤ 1+2*x by linarith),
        mul_le_mul_of_nonneg_right h (show 0 ≤ 1+x by linarith)]
    rw [exp_sub,← mul_div_assoc,le_div_iff₀ (exp_pos _),one_mul] at h₁
    exact h₁
  linarith only [side v hv,side (-v) (by simpa using hv)]

def major (H : ℕ) (A y u m : ℝ) :=
  A^(H+1)*((1-1/y)*u + m/y^(H+6))

lemma bit_size {H : ℕ} {A y P g : ℝ} (ha : 2 ≤ A) (hy : A ≤ y)
    (hp : 2*P^2 ≤ A) (hg : 0 ≤ g) (h : y^(H+4)*g ≤ P) :
    2*(A^(H+1)*(1-1/y)*g)^2 ≤ A^(H+1)/y^(H+6) ∧
    A^(H+1)/y^(H+6) ≤ 1/2 := by
  have hy₀ : 0 < y := by linarith
  have ha₀ : 0 < A := by linarith
  have h₁ : 1 ≤ y := by linarith
  have hc := pow_le_pow_left₀ ha₀.le hy (H+1)
  constructor
  · have hl : 2*A^(H+1)*P^2 ≤ y^(H+2) := by
      have hh := mul_le_mul hc hp (by positivity) (by positivity)
      rw [show H+2=H+1+1 by omega,pow_succ y (H+1)]
      linarith only [hh,mul_le_mul_of_nonneg_left hy (show 0 ≤ y^(H+1) by positivity)]
    have hs : 2*A^(H+1)*g^2*y^(H+6) ≤ 1 := by
      apply le_of_mul_le_mul_right _ (show 0 < y^(H+2) by positivity)
      rw [mul_assoc,← pow_add,show H+6+(H+2)=(H+4)*2 by omega,pow_mul]
      have hh := pow_le_pow_left₀ (by positivity) h 2
      linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*A^(H+1)),hl]
    have h₂ : 0 ≤ 1-1/y := sub_nonneg.mpr ((div_le_iff₀ hy₀).mpr (by linarith))
    have hh := pow_le_one₀ h₂ (by linarith only [show 0 ≤ 1/y by positivity] :
      1-1/y ≤ 1) (n := 2)
    rw [le_div_iff₀ (by positivity)]
    have h₃ := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ A^(H+1))
    linarith only [h₃,mul_le_mul_of_nonneg_right hh
      (by positivity : 0 ≤ (A^(H+1))^2*g^2*y^(H+6))]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := pow_le_pow_right₀ h₁ (show H+1+1 ≤ H+6 by omega)
  rw [pow_succ y (H+1)] at hh
  linarith only [hh,mul_le_mul hc (ha.trans hy) (by norm_num : (0:ℝ) ≤ 2)
    (by positivity : 0 ≤ y^(H+1))]

lemma major_step {H : ℕ} {A y u m g : ℝ} (ha : 2 ≤ A) (hy : A ≤ y)
    (hp : 2*wide (H+4)^2 ≤ A) (hg : 0 ≤ g) (h : y^(H+4)*g ≤ wide (H+4)) :
    exp (major H A y (u+g) (m-1))+exp (major H A y (u-g) (m-1)) ≤
      2*exp (major H A y u m) := by
  obtain ⟨h₁,h₂⟩ := bit_size ha hy hp hg h
  have hh := mul_le_mul_of_nonneg_right (exp_pair h₁ h₂)
    (exp_pos (major H A y u (m-1))).le
  rw [add_mul,mul_assoc (2:ℝ) (exp _),← exp_add,← exp_add,← exp_add] at hh
  unfold major at hh ⊢
  convert hh using 1 <;> congr 2 <;> ring

#print axioms major_step
end OMA.S_half_connected_spanning_subgraphs.CutFlower
