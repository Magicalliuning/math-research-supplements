import Mathlib
namespace PinchingLoss

theorem square (u v e a r : ℝ) (hr : r ≠ 0) (h : a = e + r*v^2) :
    u^2-2*u*v+a =
    u^2*(r-1)/r + e + r*(v-u/r)^2 := by
  rw [h]
  field_simp
  ring

theorem opDefect {R : Type} [Ring R] (m k : R) (n : ℕ) :
    ((n:R)-1)^2 - ((n:R)*k-1)*((n:R)*m-1) =
     (n:R)^2*(1-k*m)-(n:R)*(2-m-k) := by
  have hc : k*(n:R)=(n:R)*k := (Nat.cast_commute n k).eq.symm
  calc
    _ = (n:R)^2-2*(n:R)+(n:R)*k+(n:R)*m-(n:R)*(k*(n:R))*m := by noncomm_ring
    _ = _ := by rw [hc]; noncomm_ring

theorem cap (n h : ℝ) (hn : 2 ≤ n) (ha : 0 ≤ h) (hb : h ≤ 2-2/n) :
    h ≤ (n/2+2-2/n)*(h/(n/2+h)) := by
  rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hb)]

theorem saturated (n a b : ℝ) (hn : 2 ≤ n) (h1 : a=1-2/n)
    (h2 : b=a/(2-a^2)) :
    1+a=(n/2+2-2/n)*(1+b^2-(1+a*b)^2/2) := by
  have hp : 0 < n := by linarith
  have hl : 0 ≤ a := by rw [h1]; have := (div_le_iff₀ hp).mpr (show 2 ≤ 1*n by linarith); linarith
  have hu : a < 1 := by
    rw [h1]
    have : 0 < 2/n := by positivity
    linarith
  have he : 0 < 2-a^2 := by nlinarith
  have h : (2-a^2)*(1+b^2-(1+a*b)^2/2) = 1-a^2 := by
    rw [h2]
    field_simp
    ring
  have h' : n/2+2-2/n = n/2*(2-a^2) := by
    rw [h1]; field_simp; ring
  rw [h', mul_assoc, h, h1]
  field_simp
  ring

theorem attained4 :
    let a := (1:ℝ)/2
    let b := (2:ℝ)/7
    ((1+a)/(1+b^2)=147/106 ∧
      1-(1+a*b)^2/(2*(1+b^2))=21/53 ∧
      ((-1-1/6)*(-b)=a-1/6)) := by norm_num

#print axioms square
#print axioms opDefect
#print axioms cap
#print axioms saturated
#print axioms attained4
end PinchingLoss
