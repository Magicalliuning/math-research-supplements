import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Cycle59

-- Closing an odd cycle in the homogeneous recurrence.
theorem cycle {K : Type*} [Field K] [CharZero K] {p : ℕ}
    (r : K) (f : ℕ → K) (rec : ∀ n, f (n+1) = r * f n)
    (close : f p = f 0) (sign : r ^ p = -1) : f 0 = 0 := by
  have iter : ∀ n, f n = r^n*f 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [rec, ih, pow_succ]; ring
  rw [iter p, sign, neg_one_mul] at close
  have eq : (2 : K) * f 0 = 0 := by rw [two_mul, ← neg_eq_iff_add_eq_zero]; exact close
  exact (mul_eq_zero.mp eq).resolve_left (by norm_num)

theorem original_line (q c a : ℝ) (hc : 0 < c) (hqc : (q+1)*c=1)
    (h : (1-2*c)*a ≤ c) : (q-1)*a ≤ 1 := by
  apply le_of_mul_le_mul_left _ hc
  nlinarith [congrArg (fun x : ℝ => x*a) hqc]

theorem small (p q x y s : ℝ) (hp : 3 ≤ p) (hq : 3*p ≤ q)
    (hy : 0 < y) (hs : 1/2 ≤ s) (heq : y*s=x)
    (hx : (q-1)*x ≤ 1) : p*y < 1 := by
  have h : y ≤ 2*x := by nlinarith
  nlinarith [mul_nonneg (show 0 ≤ (q-1)-2*p by linarith) hy.le,
    mul_nonneg (show 0 ≤ q-1 by linarith) (show 0 ≤ 2*x-y by linarith),
    show 0 < y*((q-1)-2*p) from mul_pos hy (by linarith)]

theorem secant (r s t : ℝ) (hr : 0 < r) (hp : 3*r ≤ 1)
    (hs : 1-5*r^2 < s) (ht : 1-r^2 < t) :
    1-2*r < s*t := by
  have a : 0 < 1-5*r^2 := by nlinarith
  have b : 0 < t := by nlinarith
  have c : (1-5*r^2)*(1-r^2) < s*t :=
    lt_trans (mul_lt_mul_of_pos_left ht a) (mul_lt_mul_of_pos_right hs b)
  nlinarith [sq_nonneg (r^2), mul_nonneg hr.le (sub_nonneg.mpr hp)]

theorem gap (p u v k l : ℝ) (hp : 3 ≤ p) (hu : 0 < u) (huv : u < v)
    (hsep : (p-2)*v < p*u) (hl : 1 ≤ l) (hk : k ≤ p)
    (hd : k ≤ l ∨ l+2 ≤ k) : k*u ≠ l*v := by
  intro he
  rcases hd with h|h
  · nlinarith [mul_le_mul_of_nonneg_right h hu.le,
      mul_pos (show 0 < l by linarith) (sub_pos.mpr huv)]
  · have h1 : (p-2)*k ≥ p*l := by
      nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ p-2 by linarith)]
    have h2 := mul_le_mul_of_nonneg_right h1 hu.le
    have h3 := mul_lt_mul_of_pos_left hsep (show 0 < l by linarith)
    nlinarith [congrArg (fun x : ℝ => (p-2)*x) he]

theorem field_obstruction {K : Type*} [Field K]
    (S : Subfield K) (q w : K) (hq : q ∈ S) (h2 : q ≠ 2)
    (hw : w ∉ S) : (q-2)*w ∉ S := by
  intro h
  have hm : q-2 ∈ S := S.sub_mem hq (by simp)
  have e := S.div_mem h hm
  rw [mul_comm, mul_div_cancel_right₀ _ (sub_ne_zero.mpr h2)] at e
  exact hw e

#print axioms cycle
#print axioms original_line
#print axioms small
#print axioms secant
#print axioms gap
#print axioms field_obstruction
end Cycle59
