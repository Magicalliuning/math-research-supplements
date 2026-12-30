import Mathlib

/-! Local algebra for digit rotation separation, with no new axioms. -/
namespace A402459.JetSeparation

theorem square_modulus (g D z : ℤ) (hg : g ∣ z) : D*g^2 ∣ D*z^2 := by
  obtain ⟨k, rfl⟩ := hg
  exact ⟨k^2, by ring⟩

theorem square_no_cancel {K : Type*} [Field K] (I : Finset ℕ) (b c : ℕ → K)
    (hz : ∑ i ∈ I, ∑ j ∈ I, (b i*b j)*(c i*c j) = 0) :
    ∑ i ∈ I, b i*c i = 0 := by
  have ht : (∑ i ∈ I, b i*c i)^2 = 0 := by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Eq.trans ?_ hz
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [sq] at ht
  exact (mul_eq_zero.mp ht).elim id id

theorem cyclic_divide (R : Type*) [CommRing R] (A B C X Y Z t r : R)
    (h : A*X = B*Y) (hX : X = r*Y+t*Z) (hB : B = r*A+t*C)
    (ht : IsUnit t) : A*Z = C*Y := by
  apply ht.mul_right_inj.mp
  linear_combination h - A*hX + Y*hB

theorem jets_cross (R : Type*) [CommRing R] (a b c d J P : R)
    (h : P ∣ b-a*J) (k : P ∣ d-c*J) : P ∣ a*d-c*b := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := k
  refine ⟨a*t-c*s, ?_⟩
  linear_combination a*ht - c*hs

theorem local_row (R : Type*) [CommRing R] (A B X Y a b : R)
    (h : A*X = B*Y) (k : a*B = A*b) : A*(a*X-b*Y) = 0 := by
  linear_combination a*h + Y*k

theorem divided_gcd (g D z A B v k : ℤ) (h : A*(D*z) - B*(g*v) = g^2*k) :
    g ∣ A*(D*z) :=
  ⟨g*k+B*v, by linear_combination h⟩

theorem next_order (g a b v w t : ℤ) (hg : g ≠ 0)
    (h : a*(g*v*w)-b*(g*v) = g^2*t) : g ∣ v*(w*a-b) := by
  refine ⟨t, ?_⟩
  apply mul_left_cancel₀ hg
  linear_combination h

theorem quotient_bound (f u a : ℝ) (hf : |f| ≤ a)
    (hu : |u| ≤ a/2) : |(u-f)/3| ≤ a/2 := by
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 3)]
  have ht := abs_sub u f
  linarith

theorem root_sign (a b x y : ℤ) :
    (a+b)*(y-x)-(a-b)*(y+x) = -2*(a*x-b*y) := by ring

theorem determinant (p a b c d x : ℤ)
    (h : p ∣ a+x*b) (k : p ∣ c+x*d) : p ∣ a*d-c*b := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨s, hs⟩ := k
  refine ⟨r*d-s*b, ?_⟩
  linear_combination d*hr - b*hs

def affine (a b c d x y : ℤ) : ℤ := 2*a*c+(b*c+d*a)*x+(b*c-d*a)*y

theorem affine_plus (a b c d x y : ℤ) :
    affine a b c d x y = 2*c*(a+b*x)+(b*c-d*a)*(y-x) := by
  unfold affine
  ring

theorem affine_minus (a b c d x y : ℤ) :
    affine a b c d x y = 2*a*(c+d*x)+(b*c-d*a)*(y+x) := by
  unfold affine
  ring

theorem swap_back (a b c d : ℚ) :
    (a+b)+(a-b) = 2*a ∧ (a+b)-(a-b) = 2*b ∧
    (c+d)+(c-d) = 2*c ∧ (c+d)-(c-d) = 2*d := by
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem rank_bound (r i j : ℕ) (hi : i ≤ 1) (hj : 0 < j)
    (hr : r ≤ i+(j-1)) : 3*j ≤ 4*j-r := by omega

theorem eliminate_all_roots (p r a b c d e f x y m n : ℤ) :
    r*(a*p*x+b*p*y+c*m+d*n)-p*(a*r*x+b*r*y+e*m+f*n)
      = (c*r-e*p)*m+(d*r-f*p)*n := by ring

theorem gcd_countercheck :
    Nat.gcd 3 ((12-3)/Nat.gcd 3 12) = 3 := by decide

theorem near_full (r i j : ℕ) (hi : i ≤ 1) (hr : 3 ≤ r) (hk : r ≤ i+j) :
    2 ≤ j := by omega

theorem merge_branches (a b c d x y : ℤ) :
    let f := 4*a*b - 2*a*d*(y-x) + 2*b*c*(y+x)
    (f = 4*b*(a+x*c) + 2*(b*c-a*d)*(y-x)) ∧
    (f = 4*a*(b+x*d) + 2*(b*c-a*d)*(y+x)) := by
  dsimp
  constructor <;> ring

theorem denominator_loss (u v g f t z : ℤ) (ht : u*v ∣ t*f)
    (hz : t ∣ 2) (hq : z = 2*(g*u)*(g*v)) : z ∣ 4*g^2*f := by
  obtain ⟨a,ha⟩ := ht
  obtain ⟨b,hb⟩ := hz
  refine ⟨a*b, ?_⟩
  rw [hq]
  linear_combination 2*g^2*b*ha + 2*g^2*f*hb

#print axioms square_modulus
#print axioms square_no_cancel
#print axioms cyclic_divide
#print axioms jets_cross
#print axioms local_row
#print axioms divided_gcd
#print axioms next_order
#print axioms quotient_bound
#print axioms root_sign
#print axioms determinant
#print axioms affine_plus
#print axioms affine_minus
#print axioms swap_back
#print axioms rank_bound
#print axioms eliminate_all_roots
#print axioms gcd_countercheck
#print axioms near_full
#print axioms merge_branches
#print axioms denominator_loss
end A402459.JetSeparation
