import LayerCost

/-! Sum the two bounds on the revealed squared jump. -/
noncomputable section
open Real
namespace FairCube

def cost (T m : ℕ) (D : ℝ) :=
  sqrt (↑(min T m):ℝ) + 2*D*(1 / sqrt T - 1 / sqrt (↑(max T m):ℝ))

@[simp] lemma cost_zero (T : ℕ) (D : ℝ) : cost T 0 D = 0 := by simp [cost]

lemma cost_limit (T m : ℕ) {D : ℝ} (hd : 0 ≤ D) :
    cost T m D ≤ sqrt T + 2*D/sqrt T := by
  unfold cost
  have hp : 0 ≤ D*(1/sqrt (↑(max T m):ℝ)) := by positivity
  rw [div_eq_mul_one_div (2*D)]
  linarith only [sqrt_le_sqrt (Nat.cast_le.mpr (min_le_left T m) :
    (↑(min T m):ℝ) ≤ T),hp]

lemma early_fee {m u v z b : ℝ} (_hm : 0 < m) (_hu : 0 ≤ u) (hv : 0 < v)
    (h₁ : u^2=m-1) (h₂ : v^2=m) (hz : 0 ≤ z) (hb : z ≤ b)
    (hs : m*z^2 ≤ 1/4) : z^2 ≤ (v-u)*b := by
  have h : 2*v*z ≤ 1 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
    linarith only [hs,congrArg (· * z^2) h₂]
  have hp : z ≤ v-u := by
    apply le_of_mul_le_mul_left _ hv
    linarith only [h,h₁,h₂,sq_nonneg (v-u)]
  simpa only [pow_two] using mul_le_mul hp hb hz (hz.trans hp)

lemma late_fee {m u v z D b : ℝ} (hu : 0 < u) (hv : 0 < v) (hd : 0 ≤ D) (hb : 0 ≤ b)
    (h₁ : u^2=m-1) (h₂ : v^2=m) (hs : m^2*z^2 ≤ D*v*b) :
    z^2 ≤ 2*D*(1/u-1/v)*b := by
  have hh : u ≤ 2*v^2*(v-u) := by
    have hp : u ≤ v := (pow_le_pow_iff_left₀ hu.le hv.le
      (by decide : (2:ℕ) ≠ 0)).mp (by linarith)
    linarith only [mul_le_mul_of_nonneg_left (sq_nonneg (v-u)) hv.le,
      congrArg (v * ·) h₁,congrArg (v * ·) h₂,hp]
  apply le_of_mul_le_mul_left _ (show 0 < v^4 by positivity)
  have hs' : v^4*z^2 ≤ D*v*b := by
    rw [show v^4=(v^2)^2 by ring,h₂]
    exact hs
  apply hs'.trans
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg hd hb)]

lemma layer_cost_step {T m : ℕ} {D b z : ℝ} (ht : 0 < T) (hm : 0 < m)
    (hd : 0 ≤ D) (hz : 0 ≤ z) (hb : z ≤ b) (hs : (m:ℝ)*z^2 ≤ 1/4)
    (hf : (m:ℝ)^2*z^2 ≤ D*sqrt m*b) :
    z^2 + cost T (m-1) D * b ≤ cost T m D * b := by
  have h₁ : sqrt (↑(m-1):ℝ)^2=(m:ℝ)-1 := by
    rw [sq_sqrt (by positivity),Nat.cast_sub hm,Nat.cast_one]
  have h₂ := sq_sqrt (Nat.cast_nonneg (α := ℝ) m)
  unfold cost
  rcases le_or_gt m T with h|h
  · rw [min_eq_right h,min_eq_right (by omega : m-1 ≤ T),max_eq_left h,
      max_eq_left (by omega : m-1 ≤ T)]
    linarith only [early_fee (by positivity : 0 < (m:ℝ)) (sqrt_nonneg _)
      (by positivity) h₁ h₂ hz hb hs]
  have hp : 0 < m-1 := by omega
  rw [min_eq_left h.le,min_eq_left (by omega : T ≤ m-1),max_eq_right h.le,
    max_eq_right (by omega : T ≤ m-1)]
  linarith only [late_fee (by positivity) (by positivity) hd (hz.trans hb) h₁ h₂ hf]

#print axioms layer_cost_step
end FairCube
