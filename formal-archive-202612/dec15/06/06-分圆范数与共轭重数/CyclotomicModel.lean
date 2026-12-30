import Mathlib

/-! Local identities and fixed arithmetic inputs. This does not assert H1. -/
namespace A402459.CyclotomicModel

theorem order_inputs :
    (3:ℕ)^8 % 17 = 16 ∧ 3^8 % 289 ≠ 288 ∧
    3^14 % 29 = 28 ∧ 3^4 % 29 ≠ 1 ∧ 3^14 % 841 ≠ 840 ∧
    29 % 3 = 2 ∧ 29^2 % 9 ≠ 1 ∧ 168 % 16 = 8 ∧ 168 % 28 = 0 := by
  norm_num

theorem two_halves {A : Type*} [CommRing A] (u v : A) :
    (u+v)^2 - (u-v)^2 = 4*u*v := by ring

theorem root_identity {A : Type*} [CommRing A] (c b z : A)
    (h : 2*(b^2-c^2)=1) :
    2*((b*z+c)^2-(c*z+b)^2) = z^2-1 := by
  linear_combination (z^2-1)*h

theorem coefficients (t : ℚ) (ht : t ≠ 0) :
    2*((1/(4*t)+t/2)^2-(1/(4*t)-t/2)^2)=1 ∧
    4*t*(1/(4*t)+t/2)=1+2*t^2 := by
  constructor <;> field_simp <;> ring

theorem target_interval (q : ℝ) (h : 27 ≤ q) :
    (1/(4*(31/100:ℝ))-(31/100:ℝ)/2)^2 < 1/2-1/(4*q) ∧
    1/2-1/(4*q) < (1/(4*(29/100:ℝ))-(29/100:ℝ)/2)^2 := by
  have hq : 0 < q := by linarith
  have hu : 1/(4*q) ≤ 1/(4*27:ℝ) := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hl : 0 < 1/(4*q) := by positivity
  constructor <;> linarith

theorem prefix_interior :
    (2:ℚ)/9 < 1/4 ∧ (1:ℚ)/4 < 3/9 ∧ (6:ℚ)/9 < 3/4 ∧ (3:ℚ)/4 < 7/9 := by
  norm_num

theorem physical_halves {A : Type*} [CommRing A] (a b u v z : A)
    (ha : 4*b*v=a*(z-1)) (hb : 2*a*u=b*(z+1)) :
    a*b*(2*((u+v)^2 - (u-v)^2)-(z^2-1))=0 := by
  linear_combination 2*a*u*ha + a*(z-1)*hb

theorem reduce_at_root {A : Type*} [CommRing A] (r s t z : A) (h : z = -1) :
    r+z*s+z^2*t=r-s+t := by rw [h]; ring

theorem unit_model {A : Type*} [CommRing A] (u v z k : A)
    (hu : u = 0) (hv : (z-1)*v = -2*k) :
    (z-1)^2*(u-v)^2 = (2*k)^2 ∧ (z-1)^2*(u+v)^2=(2*k)^2 := by
  rw [hu,zero_sub,zero_add,neg_sq,← mul_pow,hv]
  constructor <;> ring

theorem truncation (j a b : ℕ) (h : a ≠ b → j = 2*min a b)
    (h' : a = b → a+b ≤ j) : min (a+b) j = 2*min a b := by
  by_cases he : a=b
  · specialize h' he
    omega
  · specialize h he
    omega

#print axioms order_inputs
#print axioms two_halves
#print axioms root_identity
#print axioms coefficients
#print axioms target_interval
#print axioms prefix_interior
#print axioms physical_halves
#print axioms reduce_at_root
#print axioms unit_model
#print axioms truncation
end A402459.CyclotomicModel
