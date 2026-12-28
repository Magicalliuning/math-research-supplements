import Mathlib.Tactic

namespace SequentialNoise
open Finset

variable {A B : Type*} [Fintype A] [Fintype B]

/-- A nonnegative transition matrix, a present test, and a continuation. -/
noncomputable def step (M : A → B → ℝ) (f : B → ℝ) (g : A → ℝ) : ℝ :=
  ∑ a, ∑ b, M a b * f b * g a

theorem step_mono {M : A → B → ℝ} {f : B → ℝ} {g g' : A → ℝ}
    (hM : ∀ a b, 0 ≤ M a b) (hf : ∀ b, 0 ≤ f b)
    (h : ∀ a, g a ≤ g' a) :
    step M f g ≤ step M f g' := by
  unfold step
  exact sum_le_sum (fun a _ => sum_le_sum (fun b _ =>
    mul_le_mul_of_nonneg_left (h a) (mul_nonneg (hM a b) (hf b))))

theorem step_nonneg {M : A → B → ℝ} {f : B → ℝ} {g : A → ℝ}
    (hM : ∀ a b, 0 ≤ M a b) (hf : ∀ b, 0 ≤ f b)
    (hg : ∀ a, 0 ≤ g a) : 0 ≤ step M f g := by
  unfold step
  exact sum_nonneg (fun a _ => sum_nonneg (fun b _ =>
    mul_nonneg (mul_nonneg (hM a b) (hf b)) (hg a)))

/-- A history lists earlier A observations with the most recent first.
The B observation is used only by the current test. -/
noncomputable def run (M : List A → A → B → ℝ)
    (f : List A → B → ℝ) : ℕ → List A → ℝ
  | 0, _ => 1
  | n + 1, h => step (M h) (f h) (fun a => run M f n (a :: h))

theorem run_nonneg {M : List A → A → B → ℝ} {f : List A → B → ℝ}
    (hM : ∀ h a b, 0 ≤ M h a b) (hf : ∀ h b, 0 ≤ f h b)
    (n : ℕ) (h : List A) : 0 ≤ run M f n h := by
  induction n generalizing h with
  | zero => simp [run]
  | succ n ih =>
    rw [run]
    exact step_nonneg (hM h) (hf h) (fun a => ih (a :: h))

/-- The local reverse inequality has the same exponent after any
number of stages, even with history-dependent tests and kernels. -/
theorem sequential {D J : List A → A → B → ℝ} {f : List A → B → ℝ}
    (s : ℝ) (hD : ∀ h a b, 0 ≤ D h a b) (hJ : ∀ h a b, 0 ≤ J h a b)
    (hf : ∀ h b, 0 ≤ f h b)
    (reverse : ∀ h (g : A → ℝ), (∀ a, 0 ≤ g a) →
      (step (D h) (f h) g) ^ s ≤ step (J h) (f h) (fun a => (g a) ^ s))
    (n : ℕ) (h : List A) : (run D f n h) ^ s ≤ run J f n h := by
  induction n generalizing h with
  | zero => simp [run]
  | succ n ih =>
    rw [run, run]
    exact (reverse h (fun a => run D f n (a :: h))
      (fun a => run_nonneg hD hf n (a :: h))).trans
        (step_mono (hJ h) (hf h) (fun a => ih (a :: h)))

/-- Coefficient comparison for the two-point inequality. -/
theorem coeff (p n : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hn : 1 ≤ n) :
    (2*n-p)*(1-p)*(2*n+1) ≤ (2*n-p)*(2*n+1-p) := by
  have h : 0 ≤ 2*n-p := by linarith
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith) h

/-- The two norms are bounded by the square root of the two factors. -/
theorem twoPoint (x y p u v : ℝ)
    (h : 0 ≤ 1-p) (hu : u^2 ≤ 1-(1-p)*x^2) (hv : v^2 ≤ 1-(1-p)*y^2)
    (hs : 0 ≤ 1-(1-p)*x*y) : u*v ≤ 1-(1-p)*x*y := by
  have b := mul_le_mul hu hv (sq_nonneg v) ((sq_nonneg u).trans hu)
  have c : (u*v)^2 ≤ (1-(1-p)*x*y)^2 := by
    rw [mul_pow]
    apply b.trans
    nlinarith only [mul_nonneg h (sq_nonneg (x-y))]
  nlinarith only [c,hs]

#print axioms step_mono
#print axioms step_nonneg
#print axioms run_nonneg
#print axioms sequential
#print axioms coeff
#print axioms twoPoint
end SequentialNoise
