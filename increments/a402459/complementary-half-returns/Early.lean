import Straight

namespace HalfRepeat

theorem range_e {M c v e J t : ℤ}
    (_hm : 0<M) (hc : 0<c) (hc' : 4*c<M)
    (hv : -M<9*v) (hv' : 2*v<M) (he : v=c+J*e)
    (ht : 0<t) (hj : t≤2*J) (hd : M∣t*e) : e=0 := by
  by_contra hn
  have h1 := Int.le_of_dvd (abs_pos.mpr (mul_ne_zero ht.ne' hn)) ((dvd_abs _ _).mpr hd)
  rw [abs_mul,abs_of_pos ht] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_right hj (abs_nonneg e))
  rw [mul_assoc,←abs_of_nonneg (show 0≤J by omega),←abs_mul] at h2
  rw [show J*e=v-c by omega] at h2
  rcases le_total c v with h|h
  · rw [abs_of_nonneg (by omega : 0≤v-c)] at h2
    omega
  · rw [abs_of_nonpos (by omega : v-c≤0)] at h2
    omega

/-- A single grid, using only the lower n digits. -/
theorem delay {X n d J t : ℕ} {D a b : ℤ}
    (f : Data n X D a b) (h : Legal n X)
    (hb : 3*D^2<4*b^2) (hd : 2≤d) (hd' : d<n)
    (hr : D∣((3:ℤ)^d-1)*b)
    (ht : 0<t) (hj : t≤2*J) (hL : J*d≤n)
    (hk : D^2∣((3:ℤ)^(t*d)-1)*b^2) : False := by
  obtain ⟨e,he,hc⟩ := straight f h hb hd hd'.le hr
  have hdv : D^2∣(t:ℤ)*e := by
    have h1 := dvd_sub hk (lift_multiple (j:=t) hr)
    have h2 := dvd_mul_of_dvd_right he (t:ℤ)
    convert dvd_add h1 h2 using 1
    ring
  have hJ : 0<J := by omega
  have hD := f.pos
  have hs : b^2<D^2 := by have := f.small; nlinarith
  have hjd := hd.trans (Nat.le_mul_of_pos_left d hJ)
  have hz := range_e (by positivity : 0<D^2) (by omega : 0<D^2-b^2) (by omega)
    (lower_mark f hL hjd) (below_mark f h hL) (hc J hJ hL)
    (by exact_mod_cast ht : 0<(t:ℤ)) (by exact_mod_cast hj) hdv
  rw [hz,zero_sub,dvd_neg] at he
  have := force f (by omega : 0<d) hd' he
  have := h d hd'
  omega

theorem gcd_return {D b : ℤ} {k m : ℕ}
    (hk : D∣((3:ℤ)^k-1)*b) (hm : D∣((3:ℤ)^m-1)*b) :
    D∣((3:ℤ)^(k.gcd m)-1)*b := by
  have hc (j : ℕ) : ((3:ℤ)^j-1).natAbs=3^j-1 := by
    have ht : 1≤(3:ℤ)^j := by
      have : 0<(3:ℤ)^j := by positivity
      omega
    zify
    rw [abs_of_nonneg (by omega : 0≤(3:ℤ)^j-1)]
    rw [Nat.cast_sub (show 1≤(3:ℕ)^j by exact_mod_cast ht)]
    simp
  have he := Int.gcd_eq_gcd_ab ((3:ℤ)^k-1) ((3:ℤ)^m-1)
  rw [Int.gcd_def,hc,hc,Nat.pow_sub_one_gcd_pow_sub_one,
    Nat.cast_sub (show 1≤(3:ℕ)^(k.gcd m) from Nat.one_le_pow _ _ (by decide))] at he
  push_cast at he
  rw [he,add_mul,mul_right_comm _ _ b,mul_right_comm ((3:ℤ)^m-1) _ b]
  exact dvd_add (dvd_mul_of_dvd_left hk _) (dvd_mul_of_dvd_left hm _)

end HalfRepeat
