import Period

namespace HalfRepeat

theorem model {n X : ℕ} {x y : ℤ} (hn : 3≤n) (hx : (X:ℤ)=x^2)
    (he : 2*y^2+1=2*x^2+((3:ℤ)^n)^2)
    (hs : 2*x^2<((3:ℤ)^n)^2) (hy : 0<y) :
    Data n X (((3:ℤ)^n)^2-1) (3^n*x-y) (3^n*y-x) := by
  let H := (3:ℤ)^n
  have hH : 27≤H := by
    unfold H
    exact_mod_cast (show 27≤(3:ℕ)^n from Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hn)
  have h3 : 3∣H := dvd_pow_self 3 (by omega : n≠0)
  have hx3 : 3∣x := by
    have sq (v : ℤ) : v^2%3=0 ∨ v^2%3=1 := by
      rw [sq,Int.mul_emod]
      rcases (by omega : v%3=0 ∨ v%3=1 ∨ v%3=2) with h|h|h <;> rw [h] <;> decide
    have := sq y
    have hh := dvd_pow h3 (by decide : 2≠0)
    change 2*y^2+1=2*x^2+H^2 at he
    have h0 : x^2%3=0 := by have := sq x;omega
    rw [pow_two,Int.mul_emod] at h0
    rcases (by omega : x%3=0 ∨ x%3=1 ∨ x%3=2) with h|h|h
    · exact Int.dvd_of_emod_eq_zero h
    · rw [h] at h0;contradiction
    · rw [h] at h0;contradiction
  change 2*y^2+1=2*x^2+H^2 at he
  change 2*x^2<H^2 at hs
  have hyh : y<H := by nlinarith
  have hlt : -H+1<x ∧ x<H := by
    constructor
    · by_contra! hh
      have hv := mul_self_le_mul_self (by omega : 0≤H-1) (by omega : H-1≤ -x)
      nlinarith
    · nlinarith
  change Data n X (H^2-1) (H*x-y) (H*y-x)
  refine ⟨by nlinarith,⟨?_,?_⟩,?_,?_,?_,?_⟩
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left (by omega : y≤H-1) (by omega : 0≤H)]
  · linear_combination (H^2-1)*he
  · rw [hx]
    ring
  · have := dvd_pow h3 (by decide : 2≠0)
    omega
  · exact dvd_sub (dvd_mul_of_dvd_left h3 _) hx3

/-- The input digit test only uses the lower half. No order hypothesis. -/
theorem both_signs {n X k : ℕ} {x y : ℤ} (hn : 3≤n) (hx : (X:ℤ)=x^2)
    (he : 2*y^2+1=2*x^2+((3:ℤ)^n)^2)
    (hs : 2*x^2<((3:ℤ)^n)^2) (hy : 0<y)
    (hw : (3^n)^2≤3*X) (h : Legal n X) (hk : 0<k)
    (hr : (((3:ℤ)^n)^2-1)^2∣(3^k-1)*(3^n*y-x)^2 ∨
      (((3:ℤ)^n)^2-1)^2∣(3^k-1)*(3^n*y+x)^2) : 2*n≤k := by
  have helper (z : ℤ) (hz : z^2=x^2)
      (hv : (((3:ℤ)^n)^2-1)^2∣(3^k-1)*(3^n*y-z)^2) : 2*n≤k := by
    have hf := model hn (hx.trans hz.symm) (by rw [hz];exact he)
      (by rw [hz];exact hs) hy
    exact first_period hf hn hw ⟨y,by ring⟩ h hk hv
  rcases hr with hr|hr
  · exact helper x rfl hr
  · exact helper (-x) (by ring) (by rwa [sub_neg_eq_add])

end HalfRepeat
