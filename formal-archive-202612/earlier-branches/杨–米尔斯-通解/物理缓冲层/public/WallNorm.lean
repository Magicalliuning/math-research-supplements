import Mathlib

/-! Endpoint control for reflection norms on a finite periodic interval.
The input uses the squared Cauchy inequality for adjacent translates.
No lower bound on a transfer eigenvalue is needed. -/
namespace WallNorm

theorem slope {x y z : ℝ} (h : y^2 ≤ x*z) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    y-x ≤ z-y := by
  by_contra! h'
  have h₁ : 0 < 2*y-(x+z) := by linarith
  have h₂ : 0 < 2*y+(x+z) := by linarith
  nlinarith only [mul_pos h₁ h₂, sq_nonneg (x-z), h]

theorem rise (f : ℕ → ℝ) (n : ℕ)
    (pos : ∀ i ≤ n, 0 ≤ f i)
    (cs : ∀ i, i+2 ≤ n → f (i+1)^2 ≤ f i * f (i+2))
    (i : ℕ) (hi : i+1 ≤ n) (h : f 0 < f (i+1)) :
    f i < f (i+1) := by
  induction i with
  | zero => exact h
  | succ j ih =>
    by_cases e : f 0 < f (j+1)
    · have w := slope (cs j hi) (pos j (by omega)) (pos _ hi)
      have b := ih (by omega) e
      change f (j+1) < f (j+2)
      linarith
    · exact lt_of_le_of_lt (le_of_not_gt e) h

theorem endpoints (f : ℕ → ℝ) (n : ℕ)
    (pos : ∀ i ≤ n, 0 ≤ f i)
    (cs : ∀ i, i+2 ≤ n → f (i+1)^2 ≤ f i * f (i+2))
    (i : ℕ) (hi : i ≤ n) : f i ≤ max (f 0) (f n) := by
  by_cases e : f i ≤ f 0
  · exact e.trans (le_max_left ..)
  have s : f 0 < f i := lt_of_not_ge e
  have grow : ∀ j, i ≤ j → j ≤ n → f i ≤ f j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j hj ih =>
      intro hn
      have a := ih (by omega)
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
        (show j ≠ 0 by intro h; rw [h] at a; exact e a)
      subst j
      have b := rise f n pos cs k (by omega) (s.trans_le a)
      have w := slope (cs k hn) (pos k (by omega)) (pos _ hn)
      change f i ≤ f (k+2)
      linarith
  exact (grow n hi le_rfl).trans (le_max_right ..)

theorem twoGroups (f g : ℕ → ℝ) (n m i j : ℕ)
    (hf : ∀ a ≤ n, 0 ≤ f a) (hg : ∀ b ≤ m, 0 ≤ g b)
    (cf : ∀ a, a+2 ≤ n → f (a+1)^2 ≤ f a * f (a+2))
    (cg : ∀ b, b+2 ≤ m → g (b+1)^2 ≤ g b * g (b+2))
    (hi : i ≤ n) (hj : j ≤ m) {z : ℂ} (h : ‖z‖^2 ≤ f i * g j) :
    ‖z‖^2 ≤ max (f 0) (f n) * max (g 0) (g m) := by
  exact h.trans (mul_le_mul (endpoints f n hf cf i hi)
    (endpoints g m hg cg j hj) (hg j hj) ((hf 0 (by omega)).trans (le_max_left ..)))

end WallNorm
#print axioms WallNorm.slope
#print axioms WallNorm.rise
#print axioms WallNorm.endpoints
#print axioms WallNorm.twoGroups
