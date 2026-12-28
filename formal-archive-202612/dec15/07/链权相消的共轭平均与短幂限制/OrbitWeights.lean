import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic

namespace OrbitWeights

variable {K : Type*} [Field K]

theorem translate {ι : Type*} [Fintype ι] (v : ι → K) (e : ι ≃ ι) (c : K)
    (hc : c ≠ 1) (h : ∀ i, v (e i)=c*v i) : ∑ i, v i = 0 := by
  have he : (∑ i, v (e i))=∑ i, v i := Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hs : (∑ i, v (e i))=c*(∑ i, v i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => h i)
  have hh : (c-1)*(∑ i, v i)=0 := by linear_combination he-hs
  exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hc)

theorem powers (x y q : K) (c : ℕ) (h : x^c=q) (g : y^c=q) :
    (x*y)^c=q^2 := by rw [mul_pow,h,g,pow_two]

theorem splitPower (x y : K) (c i j : ℤ) :
    x^(c*i)*y^(c*j)=(x^c)^i*(y^c)^j := by rw [zpow_mul,zpow_mul]

theorem crossQuotient (x y : K) (c : ℕ) :
    (x/y)^c=x^c/y^c := by rw [div_pow]

theorem offsets (a b A B H : ℤ) (h : a-A=b-B)
    (h₁ : 0 ≤ A) (h₂ : 0 ≤ B) (u : A ≤ H) (v : B ≤ H) :
    -H ≤ a-b ∧ a-b ≤ H := by omega

theorem normLoss (e b r x y : ℝ) (he : 0 < e) (hb : 1 ≤ b)
    (h : e/2 ≤ b*x) (k : r*b ≤ e/8) (v : x ≤ y+r) :
    e/4 ≤ b*y := by
  nlinarith [mul_le_mul_of_nonneg_left v (show 0 ≤ b by linarith)]

theorem dominance (x y z : ℝ) (hx : 0 < x) (hy : |y| ≤ x/4)
    (hz : |z| ≤ x/4) : 0 < x+y+z := by
  rw [abs_le] at hy hz
  linarith

theorem heightCost (i j c a g t K₀ : ℝ) (hc : 0 < c)
    (ht : 0 < t) (h : i*t ≤ a) (ha : a*c ≤ K₀*j*g)
    (hg : K₀*j*g ≤ 2*K₀*j*t) : i*c ≤ 2*K₀*j := by
  apply le_of_mul_le_mul_right _ ht
  nlinarith [mul_le_mul_of_nonneg_right h hc.le]

theorem parity (x : K) (a : ℕ) : x^(2*a)=(x^a)^2 := by
  rw [Nat.mul_comm,pow_mul]

end OrbitWeights
#print axioms OrbitWeights.translate
#print axioms OrbitWeights.powers
#print axioms OrbitWeights.splitPower
#print axioms OrbitWeights.crossQuotient
#print axioms OrbitWeights.offsets
#print axioms OrbitWeights.normLoss
#print axioms OrbitWeights.dominance
#print axioms OrbitWeights.heightCost
#print axioms OrbitWeights.parity
