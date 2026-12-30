import Mathlib

/-! Local results on contact order, the Sylvester estimate, and the half-period signs. -/
namespace A402459.ShortResidue
open Finset

theorem codimension_difference (σ t r k s : ℝ) :
    σ*((t*(t+1)-(t-r)*(t-r+1))/2-r*(t-r+1)) +
       (k*(k+1)-(k-s)*(k-s+1))/2 = σ*r*(r-1)/2+k*s-s*(s-1)/2 := by ring

theorem weight_obstruction (α σ : ℝ) (h : α*α ≤ σ/2 + α^2/2) :
    α^2 ≤ σ := by nlinarith

theorem contact_limit (r α s B : ℝ)
    (h : ∀ k : ℝ, 0<k → r*k*α ≤ k*s+B) : r*α ≤ s := by
  by_contra! hn
  have hp : 0 < r*α-s := by linarith
  have hb := h ((|B|+1)/(r*α-s)) (by positivity)
  have ht := div_mul_cancel₀ (|B|+1) hp.ne'
  nlinarith [le_abs_self B]

theorem tangency {R : Type*} [CommRing R] (c1 cj Z : R) :
    Z*(c1*cj-cj*c1) = 0 := by ring

theorem row_column (s i j : ℕ) :
    2*s-j ≤ (s+i-j)+(s-i) := by omega

theorem triangular_sum (s r : ℕ) (h : s ≤ r) :
    2 * (∑ i ∈ range r, (s-i)) = s*(s+1) := by
  induction s generalizing r with
  | zero => simp
  | succ s ih =>
    cases r with
    | zero => omega
    | succ r =>
      rw [sum_range_succ']
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      rw [mul_add,ih r (by omega)]
      ring

theorem sylvester_estimate (r s : ℕ) (h : s ≤ r)
    (π : ℕ → ℕ) (hb : Set.BijOn π (↑(range (2*r))) (↑(range (2*r)))) :
    s^2 ≤ ∑ a ∈ range (2*r), (s + a%r - π a) := by
  have hπ : (∑ a ∈ range (2*r), (2*s - π a)) = ∑ j ∈ range (2*r), (2*s-j) :=
    sum_bij (fun a _ => π a) (fun _ ha => hb.mapsTo ha)
      (fun _ ha _ hb' h => hb.injOn ha hb' h)
      (fun _ ha => by obtain ⟨b,hb',he⟩ := hb.surjOn ha; exact ⟨b,hb',he⟩) (fun _ _ => rfl)
  have hr : (∑ a ∈ range (2*r), (s - a%r)) = s*(s+1) := by
    rw [two_mul, sum_range_add]
    have h1 : (∑ i ∈ range r, (s-i%r)) = ∑ i ∈ range r, (s-i) :=
      sum_congr rfl fun _ hi => by rw [Nat.mod_eq_of_lt (mem_range.mp hi)]
    have h2 : (∑ i ∈ range r, (s-(r+i)%r)) = ∑ i ∈ range r, (s-i) :=
      sum_congr rfl fun i hi => by
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (mem_range.mp hi)]
    rw [h1,h2,← two_mul,triangular_sum _ _ h]
  have hu := sum_le_sum (s := range (2*r)) (fun a _ => row_column s (a%r) (π a))
  rw [hπ,sum_add_distrib,hr] at hu
  have ht := triangular_sum (2*s) (2*r) (by omega)
  nlinarith

theorem resultant_gap (r α σ δ s : ℝ) (hr : 1 ≤ r) (hα : 0 < α)
    (hd : 0 ≤ δ) (hs : r*α ≤ s) (hh : σ+δ < α^2) :
    r^2*σ+r*δ < s^2 := by
  have h0 : 0 < r := by linarith
  have h1 := mul_lt_mul_of_pos_left hh (sq_pos_of_pos h0)
  have h2 := mul_nonneg (show 0 ≤ r^2-r by nlinarith) hd
  have h3 := pow_le_pow_left₀ (mul_pos h0 hα).le hs 2
  nlinarith

theorem circle_width (σ α w m : ℝ) (hm : 0 < m) (ha : 0 < α)
    (hu : α ≤ 1/2) (hw : w ≤ m*σ) (hs : σ < α^2) :
    2*w < α*m := by
  have h1 : 2*σ < α := by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hu)]
  nlinarith [mul_lt_mul_of_pos_left h1 hm]

theorem half_table (j m : ℕ) (hj : 0 < j) (hb : j < m)
    (h : m ≤ 2*Nat.gcd j m) : 2*j = m := by
  have h1 := Nat.le_of_dvd hj (Nat.gcd_dvd_left j m)
  have hd : Nat.gcd j m ∣ m-j := Nat.dvd_sub (Nat.gcd_dvd_right j m) (Nat.gcd_dvd_left j m)
  have h2 := Nat.le_of_dvd (show 0 < m-j by omega) hd
  omega

theorem period_cancel (Q Q' U V z : ℤ) (h : Q = U*V)
    (hu : U ≠ 0) (hz : Q ∣ U*Q'*z) : V ∣ Q'*z := by
  obtain ⟨b,hb⟩ := hz
  refine ⟨b, ?_⟩
  apply mul_left_cancel₀ hu
  rw [h] at hb
  linear_combination hb

theorem period_step (W : ℕ → ℤ) (S C : ℤ)
    (h : ∀ n, W (n+1) = S*W n - C) (r : ℕ) :
    (S-1)*(W r-W 0)=(S^r-1)*(W 1-W 0) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [h r, pow_succ]
    linear_combination S*ih + (1-S)*(h 0)

theorem sign_product {R : Type*} [CommRing R] (T ε : R)
    (h : ε^2=1) : (T-ε)*(T+ε)=T^2-1 := by linear_combination -h

theorem half_sum (T ε x y a b : ℚ)
    (he : y+x=(T+ε)*a) (hd : y-x=(T-ε)*b) (h : ε^2=1) :
    2*(T*x-ε*y)=(T^2-1)*(a-b) := by
  linear_combination (T-ε)*he - (T+ε)*hd - (a-b)*h

theorem half_diff (T ε x y a b : ℚ)
    (hd : y-x=(T+ε)*a) (he : y+x=(T-ε)*b) (h : ε^2=1) :
    2*(T*x+ε*y)=(T^2-1)*(b-a) := by
  linear_combination (T+ε)*he - (T-ε)*hd - (b-a)*h

-- d = (T+1)/2, e = T-1.  Reusing the minus sign for d would fail.
theorem wrong_sign :
    let T : ℚ := 9
    let x : ℚ := 3/2
    let y : ℚ := 13/2
    y-x=(T+1)/2 ∧ y+x=T-1 ∧
      2*(T*x+y)=(T^2-1)*(1-1/2) ∧ 2*(T*x-y)≠(T^2-1)*(1-1/2) := by norm_num

#print axioms codimension_difference
#print axioms weight_obstruction
#print axioms contact_limit
#print axioms tangency
#print axioms row_column
#print axioms triangular_sum
#print axioms sylvester_estimate
#print axioms resultant_gap
#print axioms circle_width
#print axioms half_table
#print axioms period_cancel
#print axioms period_step
#print axioms sign_product
#print axioms half_sum
#print axioms half_diff
#print axioms wrong_sign
end A402459.ShortResidue
