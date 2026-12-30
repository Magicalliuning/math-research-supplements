import Early

namespace HalfRepeat

theorem shape {X n : ℕ} {D a b : ℤ} (f : Data n X D a b)
    (hn : 3≤n) (hw : (3^n)^2 ≤ 3*X) :
    3*D^2<4*b^2 := by
  have hh : (27:ℤ)≤3^n := by
    exact_mod_cast (show 27≤(3:ℕ)^n from Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hn)
  have hs := f.small
  have hd := f.pos
  by_contra! h
  have ha : -D≤2*a ∧ 2*a≤D := by
    constructor <;> nlinarith only [h,f.norm,hd]
  have h1 : 0≤D*3^n := by positivity
  have h2 : -(29*D*3^n)≤54*(a*3^n+b) ∧ 54*(a*3^n+b)≤29*D*3^n := by
    constructor <;> linarith only [mul_le_mul_of_nonneg_right ha.1 (show 0≤(3:ℤ)^n by omega),
      mul_le_mul_of_nonneg_right ha.2 (show 0≤(3:ℤ)^n by omega),
      mul_le_mul_of_nonneg_left hh hd.le,hs.1,hs.2,h1]
  have h3 := mul_nonneg (sub_nonneg.mpr h2.1) (sub_nonneg.mpr h2.2)
  have h4 := mul_le_mul_of_nonneg_left (show ((3:ℤ)^n)^2≤3*(X:ℤ) by exact_mod_cast hw) (sq_nonneg D)
  have h5 : 0<D^2*((3:ℤ)^n)^2 := by positivity
  linarith only [h3,h4,h5,f.square]

theorem excludes_half {X n : ℕ} {D a b : ℤ} (f : Data n X D a b)
    (hb : 3*D^2<4*b^2) (hy : D∣b*3^n+a) :
    ¬D∣((3:ℤ)^n-1)*b := by
  intro hr
  have h1 : D∣a+b := by
    rw [show a+b=b*3^n+a-(3^n-1)*b by ring]
    exact dvd_sub hy hr
  have hh := f.small
  have hd := f.pos
  have ha : -b<a ∧ a<b := by
    constructor <;> nlinarith [f.norm]
  obtain ⟨z,hz⟩ := h1
  have hp : 0<z := pos_of_mul_pos_right (by omega : 0<D*z) hd.le
  have hu : z<2 := by_contra fun h =>
    (by have := mul_le_mul_of_nonneg_left (show 2≤z by omega) hd.le
        omega)
  rw [show z=1 by omega,mul_one] at hz
  have h2 : D*(4*b-3*D)=0 := by
    linear_combination f.norm-2*(b-a-D)*hz
  have ht := (mul_eq_zero.mp h2).resolve_left hd.ne'
  nlinarith

theorem denominator {X n : ℕ} {D a b : ℤ} (f : Data n X D a b)
    (hy : D∣b*3^n+a) : D∣((3:ℤ)^(2*n)-1)*b := by
  have hx : D∣a*3^n+b := by
    apply (Int.pow_dvd_pow_iff (by decide : 2≠0)).mp
    rw [←f.square]
    exact dvd_mul_right _ _
  rw [show ((3:ℤ)^(2*n)-1)*b=3^n*(b*3^n+a)-(a*3^n+b) by rw [mul_comm 2 n,pow_mul];ring]
  exact dvd_sub (dvd_mul_of_dvd_right hy _) hx

theorem first_period {X n k : ℕ} {D a b : ℤ} (f : Data n X D a b)
    (hn : 3≤n) (hw : (3^n)^2≤3*X) (hy : D∣b*3^n+a) (h : Legal n X)
    (hk : 0<k) (hr : D^2∣((3:ℤ)^k-1)*b^2) : 2*n≤k := by
  by_contra! he
  have hb := shape f hn hw
  have h1 : D∣((3:ℤ)^k-1)*b := by
    apply (Int.pow_dvd_pow_iff (by decide : 2≠0)).mp
    rw [mul_pow,sq ((3:ℤ)^k-1),mul_assoc]
    exact dvd_mul_of_dvd_right hr _
  let d := Nat.gcd k (2*n)
  have hd := gcd_return h1 (denominator f hy)
  change D∣((3:ℤ)^d-1)*b at hd
  have hp : 0<d := Nat.gcd_pos_of_pos_left _ hk
  have hp' : 2≤d := by
    by_contra! h0
    rw [show d=1 by omega,pow_one] at hd
    have hu : D^2∣4*b^2 := by
      rw [show 4*b^2=((3-1)*b)^2 by ring]
      exact pow_dvd_pow_of_dvd hd 2
    obtain ⟨z,hz⟩ := hu
    have hs : b^2<D^2 := by have := f.small; nlinarith
    have h3 : 3<z := lt_of_mul_lt_mul_left (by linarith : D^2*3<D^2*z) (sq_nonneg D)
    have := mul_le_mul_of_nonneg_left (show 4≤z by omega) (sq_nonneg D)
    linarith
  obtain ⟨t,ht⟩ : d∣k := Nat.gcd_dvd_left _ _
  obtain ⟨w,hw'⟩ : d∣2*n := Nat.gcd_dvd_right _ _
  have ht' : t<w := Nat.lt_of_mul_lt_mul_left (by omega : d*t<d*w)
  have ht0 : 0<t := Nat.pos_of_mul_pos_left (by omega : 0<d*t)
  have hdn : d≤n := by
    have := Nat.mul_le_mul_left d (show 2≤w by omega)
    omega
  have hne : d≠n := by
    intro heq
    rw [heq] at hd
    exact excludes_half f hb hy hd
  have hj : w/2*d≤n := by
    have := Nat.mul_le_mul_left d (show 2*(w/2)≤w by omega)
    rw [←mul_assoc, mul_comm d 2, mul_assoc, mul_comm d (w/2)] at this
    omega
  rw [ht,mul_comm d t] at hr
  exact delay f h hb hp' (by omega) hd ht0 (by omega : t≤2*(w/2)) hj hr

end HalfRepeat
