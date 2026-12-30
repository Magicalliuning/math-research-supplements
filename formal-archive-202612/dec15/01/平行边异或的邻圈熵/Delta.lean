import Mathlib
namespace E86Delta

theorem swap_cancel (p q a b c d : Bool) (h : xor p a = xor q b)
    (hb : xor a c = xor b d) : xor p c = xor q d := by
  revert p q a b c d
  decide

theorem swap_bound (k m u : ℝ) (hk : 0 ≤ k) (hm : k ≤ m)
    (hu : 0 ≤ u) : k*((k-1)*u) ≤ m^2*u := by
  have h := mul_self_le_mul_self hk hm
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hu
  nlinarith

theorem weighted_slot (u v : ℝ) (hu : 0 ≤ u) (hv : u ≤ v)
    (h : v ≤ 1) (a b : Bool) :
    u*(2*a.toNat-1 : ℝ)+v*(2*b.toNat-1 : ℝ) ≤
      (v-u)+2*(a && b).toNat := by
  cases a <;> cases b <;> norm_num <;> linarith

theorem minority_return (z a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hs : z+a+b+c=1) (hz : 1/2 ≤ z) :
    0 ≤ z+a-b-c ∧ 0 ≤ z-a+b-c ∧ 0 ≤ z-a-b+c := by
  constructor
  · linarith
  constructor <;> linarith

theorem inversion (z a b c : ℝ) (hs : z+a+b+c=1)
    (h₁ : 0 ≤ z+a-b-c) (h₂ : 0 ≤ z-a+b-c) (h₃ : 0 ≤ z-a-b+c) :
    1/4 ≤ z := by linarith

theorem four_veto (a b c d : Bool) (h : ¬(a && b && c && d)=true) :
    1 ≤ (!a).toNat+(!b).toNat+(!c).toNat+(!d).toNat := by
  revert a b c d
  decide

theorem witness_estimate (p q m u e : ℝ)
    (h : p/4-e ≤ q) (hq : q ≤ 4*m^2*u) : p ≤ 16*m^2*u+4*e := by
  linarith

theorem pair_cost (x h m u : ℝ)
    (ha : x^2/2 ≤ 15*h*x+(1/2)*(m^2*(16*m^2*u))) :
    x^2 ≤ 30*h*x+16*m^4*u := by
  linarith

theorem quadratic_root (x h m u : ℝ) (hh : 0 ≤ h) (hu : 0 ≤ u)
    (ha : x^2 ≤ 30*h*x+16*m^4*u) :
    x ≤ 30*h+4*m^2*Real.sqrt u := by
  by_contra! he
  have h1 : 0 < x-30*h-4*m^2*Real.sqrt u := by linarith
  have h2 : 0 < x+4*m^2*Real.sqrt u := by
    have : 0 < x := lt_of_le_of_lt (by positivity) he
    positivity
  have hp := mul_pos h1 h2
  have hs : (4*m^2*Real.sqrt u)^2 = 16*m^4*u := by
    rw [mul_pow, Real.sq_sqrt hu]
    ring
  nlinarith [mul_nonneg hh (show 0 ≤ 4*m^2*Real.sqrt u by positivity)]

theorem density_cost (m u : ℝ) (hm : 2 ≤ m) (hu : 0 ≤ u) (hb : u ≤ 1) :
    4*m^2*Real.sqrt u + (2+1/m)*m^2*u ≤ 7*m^2*Real.sqrt u := by
  have hr : u ≤ Real.sqrt u := by
    exact (Real.le_sqrt hu hu).mpr (by nlinarith)
  have h1 : 1/m ≤ 1 := (div_le_iff₀ (by linarith : 0 < m)).mpr (by linarith)
  have hp := mul_le_mul_of_nonneg_right (show 2+1/m ≤ 3 by linarith)
    (show 0 ≤ m^2*u by positivity)
  linarith [mul_le_mul_of_nonneg_left hr (sq_nonneg m)]

theorem threshold_rate (d u m : ℝ) (hd : 0 < d) (hu : 0 ≤ u)
    (hm : 0 ≤ m) (hm' : m*d^2 ≤ 65)
    (he : d ≤ 7*m^2*Real.sqrt u) :
    d^10/(7*65^2)^2 ≤ u := by
  have hc : d^5 ≤ (7*65^2)*Real.sqrt u := by
    have hp := mul_self_le_mul_self (show 0 ≤ m*d^2 by positivity) hm'
    have hs := mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg u)
    linarith [mul_le_mul_of_nonneg_right he (show 0 ≤ d^4 by positivity)]
  have hx := mul_self_le_mul_self (show 0 ≤ d^5 by positivity) hc
  rw [← sq, ← sq, mul_pow, Real.sq_sqrt hu] at hx
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < (7*65^2)^2)).mpr
  linarith

theorem abs_bias (e : ℝ) (he : 0 ≤ e) (hh : e ≤ 1/2) :
    0 ≤ 1-2*e ∧ 1-2*e ≤ 1 := by constructor <;> linarith

theorem both_parities (a b : Bool) :
    xor a b = ((a && !b) || (b && !a)) := by
  revert a b
  decide

end E86Delta

#print axioms E86Delta.swap_cancel
#print axioms E86Delta.swap_bound
#print axioms E86Delta.weighted_slot
#print axioms E86Delta.minority_return
#print axioms E86Delta.inversion
#print axioms E86Delta.four_veto
#print axioms E86Delta.witness_estimate
#print axioms E86Delta.pair_cost
#print axioms E86Delta.quadratic_root
#print axioms E86Delta.density_cost
#print axioms E86Delta.threshold_rate
#print axioms E86Delta.abs_bias
#print axioms E86Delta.both_parities
