import Mathlib

/-! Local calculations in the rotation dichotomy. -/
namespace A402459.TwoWords

private theorem factorization (x n : ℕ) (hx : 1 ≤ x) :
    (∑ i ∈ Finset.range n, x^i)*(x-1) = x^n - 1 := by
  have ht : (∑ i ∈ Finset.range n, x^i)*(x-1)+1 = x^n := by
    simpa only [Nat.sub_add_cancel hx] using geom_sum_mul_add (x-1) n
  omega

theorem denominatorStep (a b j : ℕ)
    (hj : (3:ℕ)^b ≡ 1 [MOD j]) (hab : a ∣ b) :
    j * (3^a - 1) ∣ 3^(b*j) - 1 := by
  have hsum : (∑ i ∈ Finset.range j, ((3:ℕ)^b)^i) ≡ j [MOD j] := by
    simpa using Nat.ModEq.sum (s := Finset.range j) (fun i _ => hj.pow i)
  have hdiv : j ∣ ∑ i ∈ Finset.range j, ((3:ℕ)^b)^i :=
    Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hsum)
  have hother : (3:ℕ)^a - 1 ∣ 3^b - 1 := by
    obtain ⟨u, rfl⟩ := hab
    rw [pow_mul, ← factorization _ u (Nat.one_le_pow a _ (by decide : 0 < 3))]
    exact dvd_mul_left _ _
  rw [pow_mul, ← factorization _ j (Nat.one_le_pow b _ (by decide : 0 < 3))]
  exact Nat.mul_dvd_mul hdiv hother

theorem productParity (j x y : ℕ) (h : j ≤ x+y)
    (hne : x ≠ y → j = 2*min x y)
    (heq : x = y → 2*x ≤ j) : Even j := by
  by_cases h' : x = y
  · exact ⟨x, by have := heq h'; omega⟩
  · exact ⟨min x y, by have := hne h'; omega⟩

theorem averageCost (t q : ℝ) (hq : 0 < q) :
    q/4 ≤ (t^2 + (q-t)^2)/(2*q) := by
  rw [le_div_iff₀ (by positivity : 0 < 2*q)]
  nlinarith [sq_nonneg (2*t-q)]

theorem twoVariableBudget (b s n : ℝ) (h : b+s+n=1)
    (hb : 1/3 ≤ b) (hn : n ≤ 1/2) : 1/4 < b/2+s/4+n/8 := by linarith

theorem largeDegree (b s n : ℝ) (h : b+s+n=1)
    (hb : 1/2 ≤ b) (hn : n ≤ 1/2) : 0 < b-s/3-2*n/3 := by linarith

theorem exceptionalDegree (b s n q : ℝ) (hq : 3 ≤ q)
    (h : b+s+n=1) (hb : 2*q*b=q-1) (hn : 2*q*n=1) :
    0 < b-s/3-2*n/3 := by
  apply pos_of_mul_pos_left _ (by linarith : 0 ≤ q)
  nlinarith

theorem crossCount (r u v : ℕ) (h : 3 ≤ r) (he : u+v=r) :
    3*u*v ≤ r*(r-1) := by
  by_cases h3 : r = 3
  · have hu : u ≤ 3 := by omega
    have hv : v ≤ 3 := by omega
    subst r
    interval_cases u <;> interval_cases v <;> norm_num at *
  · have h4 : (4:ℤ) ≤ r := by omega
    have hu : (u:ℤ)+v=r := by omega
    have hd : 3*(u:ℤ)*v ≤ r*((r:ℤ)-1) := by
      nlinarith [sq_nonneg ((u:ℤ)-v), mul_nonneg (show 0 ≤ (r:ℤ) by omega)
        (show 0 ≤ (r:ℤ)-4 by omega), congrArg (fun x : ℤ => x^2) hu]
    have hcast : ((r-1:ℕ) : ℤ) = (r:ℤ)-1 := by omega
    rw [← hcast] at hd
    exact_mod_cast hd

theorem differenceSign {K : Type*} [Field K]
    (z z' t t' l : K) (hz : z ≠ z') (hu : l * (t-t') = -(z-z')) :
    (z+t=z'+t' → l=1) ∧ (t-z=t'-z' → l= -1) := by
  have hn : z-z' ≠ 0 := sub_ne_zero.mpr hz
  constructor
  · intro h
    apply mul_right_cancel₀ hn
    linear_combination l*h - hu
  · intro h
    apply mul_right_cancel₀ hn
    linear_combination hu - l*h

theorem sectorBalance (m q h : ℕ) (hm : m = 2*q*h) :
    (2*(q-1)*h : ℕ) + 2*h = m ∨ q=0 := by
  by_cases hq : q=0
  · exact .inr hq
  left
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
  rw [hm, Nat.succ_sub_one, Nat.succ_eq_add_one]
  ring

#print axioms denominatorStep
#print axioms productParity
#print axioms averageCost
#print axioms twoVariableBudget
#print axioms largeDegree
#print axioms exceptionalDegree
#print axioms crossCount
#print axioms differenceSign
#print axioms sectorBalance
end A402459.TwoWords
