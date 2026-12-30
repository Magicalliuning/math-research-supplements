import Mathlib

namespace WilsonSigned

/-- Rescaled trace recursion with y=3/t and a defect bounded by B/t^3. -/
theorem trace_step {t B x y : ℝ} (ht : 3 ≤ t) (hB : 0 ≤ B)
    (hx : x ≤ B / t^2) (hy : y ≤ (1 - 3/t)*x + B/t^3) :
    y ≤ B / (t+1)^2 := by
  have ht0 : 0 < t := by linarith
  have hz : 0 ≤ 1-3/t := sub_nonneg.mpr ((div_le_iff₀ ht0).2 (by linarith))
  apply hy.trans
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left hx hz) (le_refl _))
  have hs : 0 < t+1 := by linarith
  field_simp
  nlinarith only [show 0 ≤ B*(3*t+2) by positivity]

theorem trace_decay (a : ℕ → ℝ) {t B : ℝ} (ht : 3 ≤ t) (hB : 0 ≤ B)
    (hi : a 0 ≤ B / t^2)
    (step : ∀ j : ℕ, a (j+1) ≤ (1 - 3/(t+j))*a j + B/(t+j)^3)
    (j : ℕ) : a j ≤ B/(t+j)^2 := by
  induction j with
  | zero => simpa using hi
  | succ n ih =>
    have h := trace_step (t:=t+n) (by linarith [Nat.cast_nonneg (α:=ℝ) n]) hB ih (step n)
    simpa only [Nat.cast_succ, ← add_assoc] using h

/-- Chebyshev recurrence for the scalar spectral parameter x.
    The impulse response u has initial values u0=1 and u1=2x. -/
def impulse (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 2*x
  | n+2 => 2*x*impulse x (n+1) - impulse x n

theorem invariant (x : ℝ) (n : ℕ) :
    (impulse x (n+1) - x*impulse x n)^2 +
    (1-x^2)*(impulse x n)^2 = 1 := by
  induction n with
  | zero => simp [impulse]; ring
  | succ n ih =>
    change (impulse x (n+2) - x * impulse x (n+1))^2 +
        (1-x^2)*(impulse x (n+1))^2 = 1
    rw [impulse]
    linarith only [ih]

theorem impulse_bound {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) :
    |impulse x n| ≤ (n:ℝ)+1 := by
  induction n with
  | zero => simp [impulse]
  | succ n ih =>
    have hxx : 0 ≤ 1-x^2 := by
      obtain ⟨a,b⟩ := abs_le.mp hx
      nlinarith
    have h1 : |impulse x (n+1) - x*impulse x n| ≤ 1 := by
      have ht := mul_nonneg hxx (sq_nonneg (impulse x n))
      have hm := invariant x n
      apply abs_le.mpr
      constructor <;> nlinarith
    have h2 : |x*impulse x n| ≤ (n:ℝ)+1 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right hx (abs_nonneg _)).trans (by simpa using ih)
    have h3 := abs_add_le (impulse x (n+1) - x*impulse x n) (x*impulse x n)
    rw [sub_add_cancel] at h3
    rw [Nat.cast_succ]
    linarith

open Finset
theorem forcing_cost (e : ℝ) (n : ℕ) :
    2*(n+1:ℕ)*e + 4*e*(∑ a ∈ range (n+1), (a:ℝ)) =
    2*((n:ℝ)+1)^2*e := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    push_cast at ih ⊢
    linarith only [ih]

theorem extract_ring {mass small tail value budget : ℝ}
    (lower : budget ≤ value)
    (split : value ≤ mass + small + tail)
    (ht : 4*tail ≤ budget) (hs : 4*small ≤ budget) :
    budget / 2 ≤ mass := by linarith

end WilsonSigned
#print axioms WilsonSigned.trace_step
#print axioms WilsonSigned.trace_decay
#print axioms WilsonSigned.invariant
#print axioms WilsonSigned.impulse_bound
#print axioms WilsonSigned.forcing_cost
#print axioms WilsonSigned.extract_ring
