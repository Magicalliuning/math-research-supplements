import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace Rails

noncomputable def energy (a b c : ℝ) : ℝ := (a^2+b^2+c^2+(a+b+c)^2)/12

-- The integrals of 2 r (9 - 12 r) and 2 r^2 (9 - 12 r) from zero to one.
theorem kernel : (2:ℝ)*(9/2-12/3) = 1 ∧ (2:ℝ)*(9/3-12/4) = 0 := by norm_num

theorem crossing (r f a b : ℝ)
    (h1 : r ≤ 3/4 → f ≤ a+b*r) (h2 : 3/4 ≤ r → a+b*r ≤ f) :
    (9-12*r)*f ≤ (9-12*r)*(a+b*r) := by
  rcases le_total r (3/4) with h|h
  · exact mul_le_mul_of_nonneg_left (h1 h) (by linarith)
  · exact mul_le_mul_of_nonpos_left (h2 h) (by linarith)

theorem projection (a b c : ℝ) :
    12*((2*a+b+c)/12)-3*((a+b+c)/3) = a := by ring

theorem clamp (x t v : ℝ) (h : v ≤ x) :
    0 ≤ (min x t - t)*(v-min x t) := by
  rcases le_total x t with hx|hx
  · rw [min_eq_left hx]
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · rw [min_eq_right hx]
    simp

theorem optimal (x y z t p q r : ℝ)
    (ht : t + min x t + min y t + min z t = 0)
    (hp : p ≤ x) (hq : q ≤ y) (hr : r ≤ z) :
    energy (min x t) (min y t) (min z t) ≤ energy p q r := by
  let a := min x t
  let b := min y t
  let c := min z t
  have he : t+a+b+c=0 := ht
  have eq : 12*(energy p q r - energy a b c) =
      (p-a)^2+(q-b)^2+(r-c)^2+((p-a)+(q-b)+(r-c))^2+
      2*((a-t)*(p-a)+(b-t)*(q-b)+(c-t)*(r-c)) := by
    unfold energy
    linarith only [congrArg (fun s : ℝ => 2*((p-a)+(q-b)+(r-c))*s) he]
  change energy a b c ≤ _
  have ha : 0 ≤ (a-t)*(p-a) := clamp x t p hp
  have hb : 0 ≤ (b-t)*(q-b) := clamp y t q hq
  have hc : 0 ≤ (c-t)*(r-c) := clamp z t r hr
  linarith [sq_nonneg (p-a),sq_nonneg (q-b),sq_nonneg (r-c),
    sq_nonneg ((p-a)+(q-b)+(r-c))]

theorem ramp (a b q : ℝ) :
    2*(1-a)*(q^2*(a/3+(1-a)/4)-2*b*q*(a/2+(1-a)/3)) =
    (1-a)*q*(q*(3+a)-4*b*(2+a))/6 := by ring

theorem bound (a b q : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) (hq : 0 ≤ q)
    (hm : q ≤ 4*b) :
    (1-a)*q*(q*(3+a)-4*b*(2+a))/6 ≤ max 0 (q*(3*q-8*b)/6) := by
  have h : q*(3+a)-4*b*(2+a) ≤ 3*q-8*b := by nlinarith
  rcases le_total (3*q-8*b) 0 with hj|hj
  · apply le_trans _ (le_max_left _ _)
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) hq) (h.trans hj)) (by norm_num)
  · apply le_trans _ (le_max_right _ _)
    have h1 : (1-a)*q ≤ q := by nlinarith
    have h2 : 0 ≤ (1-a)*q := mul_nonneg (by linarith) hq
    linarith [mul_le_mul_of_nonneg_left h h2, mul_le_mul_of_nonneg_right h1 hj]

theorem conjugate (b a : ℝ) :
    (b-a)*(3*(b-a)-8*b)/6=(b-a)*(-5*b-3*a)/6 := by ring

theorem central (x y : ℝ) :
    energy (-1) x y = 1/9+
      ((x-1/3)^2+(y-1/3)^2+(x+y-2/3)^2)/12 := by
  unfold energy
  ring

theorem endpoint (x y : ℝ) (hxy : x ≤ y) :
    let t := if 1 ≤ 3*x then (1:ℝ)/3 else if 1 ≤ 2*y+x then (1-x)/2 else 1-x-y
    t + min (-1) t + min x t + min y t = 0 := by
  dsimp only
  split
  next h =>
      rw [min_eq_left (by norm_num : (-1:ℝ) ≤ 1/3),min_eq_right (by linarith : 1/3 ≤ x),
        min_eq_right (by linarith : 1/3 ≤ y)]
      norm_num
  next h =>
      split
      next h' =>
          rw [min_eq_left (by linarith : -1 ≤ (1-x)/2),min_eq_left (by linarith : x ≤ (1-x)/2),
            min_eq_right (by linarith : (1-x)/2 ≤ y)]
          ring
      next h' =>
          rw [min_eq_left (by linarith : -1 ≤ 1-x-y),min_eq_left (by linarith : x ≤ 1-x-y),
            min_eq_left (by linarith : y ≤ 1-x-y)]
          ring

#print axioms kernel
#print axioms crossing
#print axioms projection
#print axioms clamp
#print axioms optimal
#print axioms ramp
#print axioms bound
#print axioms conjugate
#print axioms central
#print axioms endpoint
end Rails
