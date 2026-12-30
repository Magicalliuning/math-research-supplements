import Mathlib.Tactic
namespace Erdos564LinkTree
open Finset

/-- A numerical record of an actual split, including all four recursive calls.
    Its construction from leaves and mixed faces is in the accompanying proof. -/
inductive Record : ℕ → ℕ → ℕ → Prop
| leaf (a b : ℕ) : Record 1 a b
| join {n a b x y xr xb yr yb r s u v : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hu : 1 ≤ u) (hv : 1 ≤ v)
    (left : n ≤ 2^(1+a+b) * x) (right : n ≤ 2^(1+a+b) * y)
    (px : x ≤ xr * xb) (py : y ≤ yr * yb)
    (red : r+u ≤ a) (blue : s+v ≤ b)
    (rx : Record xr r b) (bx : Record xb a s)
    (ry : Record yr u b) (byy : Record yb a v) : Record n a b

def budget (a b : ℕ) : ℕ := 6*((a-1)*(b-1))

theorem budgetStep {a b r s u v : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (red : r+u ≤ a) (blue : s+v ≤ b) :
    (1+a+b + (budget r b + budget a s)) + (1+a+b + (budget u b + budget a v))
     ≤ budget a b + budget a b := by
  have cutR : (r-1)+(u-1)+1 ≤ a-1 := by omega
  have cutB : (s-1)+(v-1)+1 ≤ b-1 := by omega
  have l := Nat.mul_le_mul_right (b-1) cutR
  have m := Nat.mul_le_mul_left (a-1) cutB
  have z : 2*(1+a+b) ≤ 6*((a-1)+(b-1)) := by omega
  unfold budget
  nlinarith only [l,m,z]

theorem recordBound {n a b : ℕ} (T : Record n a b) : n ≤ 2 ^ budget a b := by
  induction T with
  | leaf a b => exact Nat.one_le_pow _ _ (by decide)
  | @join n a b x y xr xb yr yb r s u v ha hb hr hs hu hv left right px py red blue
      _ _ _ _ ihr ihs ihu ihv =>
    have l := left.trans (Nat.mul_le_mul_left _ (px.trans (Nat.mul_le_mul ihr ihs)))
    have m := right.trans (Nat.mul_le_mul_left _ (py.trans (Nat.mul_le_mul ihu ihv)))
    have t := Nat.mul_le_mul l m
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add] at t
    have z := budgetStep ha hb hr hs hu hv red blue
    have k := t.trans (Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) z)
    rw [pow_add] at k
    by_contra! fail
    exact (not_lt_of_ge k) (mul_self_lt_mul_self (Nat.zero_le _) fail)

theorem pairProduct (x y r u v : ℕ) (p : x ≤ r*u) (q : y ≤ r*v) :
    x+y ≤ r*(u+v) := by rw [mul_add]; omega

/-- No independent descendant assumption. -/
theorem coupled {p a : ℝ} (hlo : 0 ≤ p) (hhi : p ≤ 1) (h0 : a ≤ 2*p) (h1 : a ≤ 2*(1-p)) :
    a ≤ 4*p*(1-p) := by
  by_cases hp : p ≤ 1/2
  · nlinarith
  · nlinarith

theorem inverseMass {I : Type*} [Fintype I] (s : I → ℝ) (hs : ∀ i, 0 < s i)
    (m : ℝ) : ∑ i, (s i / m) * (1/s i) = Fintype.card I / m := by
  have h : ∀ i, (s i / m) * (1/s i) = 1/m := by
    intro i
    rw [div_mul_div_comm, mul_comm m, mul_div_mul_left _ _ (hs i).ne']
  simp_rw [h]
  simp [div_eq_mul_inv]

theorem largeCell {p size eps n k : ℝ} (he : 0 < eps) (hn : 0 < n) (hk : 0 < k)
    (lo : eps*n/k ≤ size) (mass : p = 1/(n*size)) :
    p ≤ k/(eps*n^2) := by
  have hs : 0 < size := lt_of_lt_of_le (by positivity) lo
  rw [mass, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ hk).mp lo) hn.le]

theorem pairAverage {I : Type*} [Fintype I] [Nonempty I] (w : I → ℝ) {r : ℝ}
    (bad : ∀ i, r < w i) : r < (∑ i, w i) / Fintype.card I := by
  have a : ∑ _i : I, r < ∑ i, w i := sum_lt_sum_of_nonempty univ_nonempty fun i _ => bad i
  rw [sum_const, card_univ, nsmul_eq_mul, mul_comm] at a
  exact (lt_div_iff₀ (by positivity)).mpr a

theorem exceptional {r eps a t k : ℝ} (hr : 1 ≤ r)
    (ht : 16*t^2 ≤ k)
    (hh : a ≤ 2*(3*eps+k*r)+16*t^2) : a ≤ 6*eps+3*k*r := by
  nlinarith

theorem unionFinal {x z : ℝ} (hx : 128 ≤ x) (hz : 0 ≤ z) (top : x^6*z ≤ 1) :
    x^2*z + 2*x^5*(6/x^6 + 3*z) < 1 := by
  have hp : 0 < x := by linarith
  have cmp : x^2 ≤ x^5 := pow_le_pow_right₀ (by linarith) (by decide)
  have a : x^5 * (6/x^6) = 6/x := by field_simp
  have e : x^5*z ≤ 1/x := by
    rw [le_div_iff₀ hp]
    linarith
  have c : 19/x < 1 := (div_lt_one hp).mpr (by linarith)
  have d : 19/x = 2*(6/x)+7*(1/x) := by ring
  linarith [mul_le_mul_of_nonneg_right cmp hz]

#print axioms budgetStep
#print axioms recordBound
#print axioms pairProduct
#print axioms coupled
#print axioms inverseMass
#print axioms largeCell
#print axioms pairAverage
#print axioms exceptional
#print axioms unionFinal
end Erdos564LinkTree
