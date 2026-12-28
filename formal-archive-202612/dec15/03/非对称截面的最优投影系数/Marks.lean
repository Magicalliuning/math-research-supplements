import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
namespace Marks
noncomputable section
open Finset
set_option maxHeartbeats 1000000

-- Moving the supporting segment up by h. The entire lower boundary
-- loses w per unit displacement. The upper gain is at most w.
theorem translate {w h top bot top' bot' : ℝ}
    (up : top' ≤ top + h*w) (down : bot' = bot - h*w) :
    top'+bot' ≤ top+bot := by linarith

-- Twice the mark quadrature is the sum of consecutive trapezoids.
theorem trapezoid (x h : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range (n+1), (x (i+1)-x i)*(h i+h (i+1))) =
    (x 1-x 0)*h 0+(x (n+1)-x n)*h (n+1)+
      ∑ i ∈ range n, (x (i+2)-x i)*h (i+1) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [sum_range_succ,ih,sum_range_succ]
    ring

-- Both sides of a tent use this telescoping identity.
theorem arm (x : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (x (i+2)-x i)*x (i+1)) = x n*x (n+1)-x 0*x 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

theorem score {a b left right z v : ℝ} (hz : 0 < z) (hu : z < 1)
    (h : a*z=z*v-left) (g : b*(1-z)=(1-z)*(1-v)-right) :
    a+b=1-left/z-right/(1-z) := by
  have hp : 0 < 1-z := by linarith
  field_simp
  linarith only [congrArg (fun w : ℝ => w*(1-z)) h,congrArg (fun w : ℝ => w*z) g]

theorem bound {l r z : ℝ} (hz : 0 < z) (hu : z < 1) :
    (l+r)^2 ≤ l^2/z+r^2/(1-z) := by
  have hp : 0 < 1-z := by linarith
  field_simp
  nlinarith only [sq_nonneg (l*(1-z)-r*z)]

-- Weighted tents over a finite set of inner labels.
theorem transfer {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (weight : ι → ℝ) (a : κ → ℝ) (h : ι → ℝ) (hat : κ → ι → ℝ)
    {V M K : ℝ} (hk : 0 ≤ K)
    (hw : ∀ i ∈ s, 0 ≤ weight i) (ha : ∀ j ∈ t, 0 ≤ a j)
    (hh : ∀ i ∈ s, h i ≤ ∑ j ∈ t, a j * hat j i)
    (hv : 2*V ≤ ∑ i ∈ s, weight i*h i)
    (hm : ∑ j ∈ t, a j ≤ 2*M)
    (hs : ∀ j ∈ t, ∑ i ∈ s, weight i*hat j i ≤ K) :
    V ≤ K*M := by
  have h1 : 2*V ≤ K*(2*M) := by
    calc
      _ ≤ ∑ i ∈ s, weight i*h i := hv
      _ ≤ ∑ i ∈ s, weight i*(∑ j ∈ t, a j * hat j i) :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hh i hi) (hw i hi)
      _ = ∑ j ∈ t, a j*(∑ i ∈ s, weight i*hat j i) := by
        simp only [Finset.mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
      _ ≤ ∑ j ∈ t, a j*K := sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (hs j hj) (ha j hj)
      _ = K * ∑ j ∈ t, a j := by rw [← sum_mul,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hm hk
  linarith only [h1]
#print axioms translate
#print axioms trapezoid
#print axioms arm
#print axioms score
#print axioms bound
#print axioms transfer

theorem rows {X Y V D G H u v k : ℝ} (h : X ≤ k*V)
    (p : V ≤ Y-D*u) (q : V ≤ X+D*v) (hk : 0 ≤ k)
    (c : 0 ≤ G) (d : 0 ≤ H) :
    G*(X-k*(Y-D*u))+H*((1-k)*X-k*D*v) ≤ 0 := by
  have hp := mul_le_mul_of_nonneg_left p hk
  have hq := mul_le_mul_of_nonneg_left q hk
  have l : X-k*(Y-D*u) ≤ 0 := by linarith
  have r : (1-k)*X-k*D*v ≤ 0 := by linarith
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos c l) (mul_nonpos_of_nonneg_of_nonpos d r)

-- Projected marks 1/10,1/4,3/4,9/10. Even the continuous cap bound loses.
theorem sharper :
    let a : ℚ := 1/10
    let b : ℚ := 1/4
    let c : ℚ := 3/4
    let d : ℚ := 9/10
    1-a*b/b-(1-d)*(1-c)/(1-b) = 13/15 ∧
    1-a*b/c-(1-d)*(1-c)/(1-c) = 13/15 ∧
    (c-a)*1 + (d-b)*(1/3) = 13/15 ∧
    13/15 < 1-4*a*b ∧ 1-4*a*b = 9/10 := by decide +kernel

-- On an ordering cell A = first two distances product, B = last pair.
theorem clear {w x l r M V : ℝ} (hx : 0 < x) (hw : x < w) :
    (V ≤ (1-l/(w*x)-r/(w*(w-x)))*M) ↔
    w*x*(w-x)*V ≤ (w*x*(w-x)-l*(w-x)-r*x)*M := by
  have hw' := hx.trans hw
  have hd : 0 < w-x := by linarith
  rw [← mul_le_mul_iff_right₀ (show 0 < w*x*(w-x) by positivity)]
  field_simp
#print axioms rows
#print axioms sharper
#print axioms clear
end
end Marks

