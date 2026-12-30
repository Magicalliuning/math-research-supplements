import Defect

noncomputable section
namespace Clone2.Bell
open Matrix
open scoped ComplexOrder MatrixOrder
variable {A B J : Type} [Fintype A] [Fintype B] [DecidableEq B] [Fintype J]
variable {X : State A B} {L : J → State A B →ₗ[ℝ] State A B} {q : ℝ}

private theorem trade {m b d q : ℝ} (hq : 0 < q)
    (h : ∀ r u : ℝ, 0 ≤ r → 0 ≤ u →
      (r*u - q*r*u*(r+u))*m ≤ u*b+(r+u)*d)
    {e : ℝ} (he : 0 < e) : e * m ≤ 4*q*(1+e)*(e*b+(1+e)*d) := by
  let r := (2*q*(1+e))⁻¹
  have hr : 0 < r := by unfold r; positivity
  have heq : 2*q*(1+e)*r = 1 := mul_inv_cancel₀ (by positivity)
  have step := h r (e*r) hr.le (mul_pos he hr).le
  have aux : e*r/2 * m ≤ e*b+(1+e)*d := by
    apply (mul_le_mul_iff_right₀ hr).mp
    linarith only [step,congrArg (fun z : ℝ => z * (e*r*r*m)) heq]
  linarith only [mul_le_mul_of_nonneg_left aux (by positivity : 0 ≤ 4*q*(1+e)),
    congrArg (fun z : ℝ => z*(e*m)) heq]

theorem robust_pair (h : Ceiling L q) (hq : 0 < q) (X : State A B)
    (P : Op (Label × B)) (p : Projection P) {e : ℝ} (he : 0 < e) :
    e * mass (insert (read X)*P) ≤ 4*q*(1+e)*
      (e*pairing (insert (read X)*P) (X*P)+(1+e)*deficit X L q) :=
  trade hq (two_trials h X P p) he

theorem robust_mass (h : Ceiling L q) (hq : 0 < q) (X : State A B)
    (P : Op (Label × B)) (p : Projection P) {e : ℝ} (he : 0 < e) :
    e * mass (insert (read X)*P) ≤ (1+e)^2 *
      (16*q^2*e*mass (X*P) + 8*q*deficit X L q) := by
  have a := robust_pair h hq X P p he
  have b := mnn (insert (read X)*P - (4*q*(1+e)) • (X*P))
  rw [minus, scaleM, scaleP] at b
  linarith only [a, mul_nonneg he.le b]

private theorem limit_zero {a b : ℝ}
    (h : ∀ e : ℝ, 0 < e → e*a ≤ (1+e)^2*(e*b)) : a ≤ b := by
  by_contra! hn
  let e := min 1 ((a-b)/(4*(|b|+1)))
  have hp : 0 < e := lt_min one_pos (div_pos (by linarith) (by positivity))
  have he : e ≤ 1 := min_le_left _ _
  have h₁ : e * (4 * (|b|+1)) ≤ a-b := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have h₂ : a ≤ (1+e)^2*b := by
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [h e hp]
  linarith only [h₁,h₂,hp,mul_nonneg hp.le (abs_nonneg b),
    mul_le_mul_of_nonneg_left (le_abs_self b) (by positivity : 0 ≤ 2*e+e^2),
    mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr he)) (abs_nonneg b)]

theorem optimal_mass (h : Opt X L q) (P : Op (Label × B)) (p : Projection P) :
    mass (insert (read X)*P) ≤ 16*q^2*mass (X*P) := by
  apply limit_zero
  intro e he
  have hb := robust_mass h.comparison h.positive X P p he
  rw [deficit,h.equality,sub_self,mul_zero,add_zero] at hb
  linarith only [hb]

end Clone2.Bell
