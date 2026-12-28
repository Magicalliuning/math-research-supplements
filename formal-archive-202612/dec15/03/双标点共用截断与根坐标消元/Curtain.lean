import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Curtain

theorem shared (p q r s c : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hp : r ≤ p) (hq : s ≤ q) :
    let t := max (-r) (min c s)
    0 ≤ p+t ∧ 0 ≤ q-t ∧
    (max 0 (min (p+c) (p+s)))^2 - (p-r)^2 ≤ (p+t)^2 - (p-r)^2 ∧
    (max 0 (min (q-c) (q+r)))^2 - (q-s)^2 ≤ (q-t)^2 - (q-s)^2 := by
  dsimp only
  have ht : -r ≤ max (-r) (min c s) := le_max_left _ _
  have hu : max (-r) (min c s) ≤ s := max_le (by linarith) (min_le_right _ _)
  have h1 : 0 ≤ p+max (-r) (min c s) := by linarith
  have h2 : 0 ≤ q-max (-r) (min c s) := by linarith
  refine ⟨h1,h2,sub_le_sub ?_ le_rfl,sub_le_sub ?_ le_rfl⟩
  · apply pow_le_pow_left₀ (le_max_left _ _)
    apply max_le h1
    have := le_max_right (-r) (min c s)
    cases le_total c s with
    | inl h => rw [min_eq_left h] at this ⊢; exact le_trans (min_le_left _ _) (by linarith)
    | inr h => rw [min_eq_right h] at this ⊢; exact le_trans (min_le_right _ _) (by linarith)
  · apply pow_le_pow_left₀ (le_max_left _ _)
    apply max_le h2
    cases le_total (-r) (min c s) with
    | inl h => rw [max_eq_right h]; exact le_trans (min_le_left _ _) (by linarith [min_le_left c s])
    | inr h => rw [max_eq_left h]; exact le_trans (min_le_right _ _) (by linarith)

theorem residual (A a b p z h w d : ℝ) (hp : (A-a)*p=b+a*h) :
    (A+z)*(p+d)-(w-z*h) = (a+z)*(p+h+d)+b-w+(A-a)*d := by
  linarith

theorem price (A a b B : ℝ) (h : a^2+b^2 ≤ A*a-B*b) :
    (b+B)*b ≤ a*(A-a) := by linarith

theorem remove (a U A b v B D E F : ℝ) (h : D*(A-a)=E*(A-U)+F*(U-a)) :
    (A-a)*((b+B)*D+(v-B)*E-(b+v)*F) =
    ((A-a)*(v-B)+(A-U)*(b+B))*(E-F) := by
  linarith [congrArg (fun n : ℝ => (b+B)*n) h]

theorem lower (A a U b v B : ℝ) (h : b^2+a^2 ≤ A*a-B*b)
    (hu : a ≤ U) :
    (A-a)*(v*b+b^2+a^2-U*a) ≤ b*((A-a)*(v-B)+(A-U)*(b+B)) := by
  linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu)]

theorem curve (m l c v u : ℝ) (hm : 0 < m) (hl : 0 < l) (hc : 0 < c)
    (h : 6*l*(m*u-v^2) ≥ c*m^3) :
    32*c*(v-u) ≤ 3*l := by
  have H : 0 ≤ 3*l*(3*l*m - 32*c*m*(v-u)) := by
    linarith [mul_nonneg (sq_nonneg (3*l-4*c*m)) hm.le,
      mul_nonneg (mul_nonneg hl.le hc.le) (sq_nonneg (v-m/2)),
      mul_le_mul_of_nonneg_left h hc.le]
  have := nonneg_of_mul_nonneg_right H (by linarith : 0 < 3*l)
  exact le_of_mul_le_mul_right (by linarith) hm

theorem ratio (m h d : ℝ) (hm : 0 ≤ m)
    (hh : m ≤ h) (hd : h^2 ≤ m^2 + d^2) :
    2*m*(h-m) ≤ d^2 ∧ h-m ≤ |d| := by
  have h₁ := abs_nonneg d
  constructor
  · nlinarith [sq_nonneg (h-m)]
  · nlinarith [sq_abs d, mul_nonneg hm h₁]

def a (p : ℝ) := 10*p^2-1-5*p^4
def b (p : ℝ) := 5*p-10*p^3+p^5
theorem ends :
    1422/1000 < b (375/1000)+a (375/1000)/4 ∧
    1422/1000 < b (57/100)+a (57/100)/4 ∧ 17/10 < a (57/100) ∧
    7/10 < b (635/1000) ∧ a (635/1000) < 9/4 ∧
    (3-(17/10:ℝ))*(1+17/10)^3 > (3-5/2)*(1+5/2)^3 ∧
    (306/100-2*(5/6)+(224/1000:ℝ)*(5/6))/(4*5/6) = 474/1000 := by
  norm_num [a,b]

#print axioms ratio
#print axioms ends
#print axioms shared
#print axioms residual
#print axioms price
#print axioms remove
#print axioms lower
#print axioms curve
end Curtain
