import ThabitRoughSigmaGap

/-! A rational bracket with determinant one gives a one-sided gap between
powers of three and two. Only the two endpoint powers need to be evaluated. -/
namespace ThabitSmoothPowerGap

private theorem upper_side {r s a b : ℕ} (hi : 3^s ≤ (2:ℕ)^r) (hs : 0<s) (above : 2^a < (3:ℕ)^b) : s*a < r*b := by
  by_contra! le
  have wrong : ((3:ℕ)^b)^s ≤ (2^a)^s := calc
    _ = (3^s)^b := pow_right_comm ..
    _ ≤ (2^r)^b := Nat.pow_le_pow_left hi _
    _ = 2^(r*b) := (pow_mul ..).symm
    _ ≤ 2^(s*a) := Nat.pow_le_pow_right (by decide) le
    _ = _ := by rw [Nat.mul_comm s a,pow_mul]
  exact (not_lt_of_ge wrong) (Nat.pow_lt_pow_left above hs.ne')

theorem gap {p q r s a b : ℕ} (det : q*r=p*s+1) (hs : 0<s) (low : 2^p ≤ (3:ℕ)^q) (high : 3^s ≤ (2:ℕ)^r)
    (width : b<q+s) (above : 2^a < (3:ℕ)^b) : 3^q*2^a ≤ (2:ℕ)^p*3^b := by
  have upper := upper_side high hs above
  let u := r*b-s*a
  have up : 1 ≤ u := by dsimp [u]; omega
  have ue : r*b=u+s*a := by dsimp [u]; omega
  have detb := congrArg (fun z : ℕ => z*b) det
  have dela := congrArg (fun z : ℕ => z*a) det
  have side : q*a ≤ p*b := by
    by_contra! fail
    have h1 := Nat.mul_le_mul_left q up
    have h2 := Nat.mul_le_mul_left s (show p*b+1 ≤ q*a by omega)
    have us := congrArg (fun z : ℕ => q*z) ue
    nlinarith only [h1,h2,us,detb,width]
  let v := p*b-q*a
  have ve : p*b=v+q*a := by dsimp [v]; omega
  have qu : q*u=b+s*v := by
    have l := congrArg (fun z : ℕ => q*z) ue
    have h := congrArg (fun z : ℕ => s*z) ve
    nlinarith only [l,h,detb]
  have pu : p*u=a+r*v := by
    have l := congrArg (fun z : ℕ => p*z) ue
    have h := congrArg (fun z : ℕ => r*z) ve
    nlinarith only [l,h,dela]
  have positive2 (j : ℕ) : (0:ℚ)<2^j := by positivity
  have lowQ : (1:ℚ) ≤ 3^q/2^p := (one_le_div (positive2 p)).mpr (by exact_mod_cast low)
  have highQ : (1:ℚ) ≤ 2^r/3^s := (one_le_div (by positivity)).mpr (by exact_mod_cast high)
  have identity : (3:ℚ)^b/2^a=(3^q/2^p)^u*(2^r/3^s)^v := calc
    (3:ℚ)^b/2^a = (3^(b+s*v)*2^(r*v))/(2^(a+r*v)*3^(s*v)) := by rw [pow_add,pow_add]; field_simp
    _ = (3^q/2^p)^u*(2^r/3^s)^v := by rw [←qu,←pu]; simp only [div_pow,←pow_mul]; ring
  have power : (3:ℚ)^q/2^p ≤ (3^q/2^p)^u := by simpa only [pow_one] using pow_le_pow_right₀ lowQ up
  have ratio : (3:ℚ)^q/2^p ≤ 3^b/2^a := by rw [identity]; exact le_trans power (le_mul_of_one_le_right (by positivity) (one_le_pow₀ highQ))
  have cross := (div_le_div_iff₀ (positive2 p) (positive2 a)).mp ratio
  exact_mod_cast (show (3:ℚ)^q*2^a ≤ 2^p*3^b by linarith only [cross])

set_option exponentiation.threshold 2000000 in
theorem million {a b : ℕ} (range : b ≤ 1000000) (above : 2^a < (3:ℕ)^b) :
    300001*2^a ≤ (300000:ℕ)*3^b := by
  have cross := gap (p:=1384227) (q:=873350) (r:=301994) (s:=190537) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by omega) above
  have base : 300001*(2:ℕ)^1384227 ≤ 300000*3^873350 := by decide +kernel
  have combined := (Nat.mul_le_mul_right (2^a) base).trans (show (300000*3^873350)*(2:ℕ)^a ≤ 300000*(2^1384227*3^b) by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 300000 cross)
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos 1384227)
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using combined

#print axioms gap
#print axioms million
end ThabitSmoothPowerGap
