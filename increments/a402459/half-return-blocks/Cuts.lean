import HalfBasic

namespace HalfRepeat

def mark (X i len : ℕ) (D P : ℤ) : ℤ := P * 3^(len-i) - D^2*(X/3^i:ℕ)
def back (n X i : ℕ) (D a b : ℤ) := mark X i n D (a^2*3^n+2*a*b)
def front (n X i : ℕ) (D a : ℤ) := mark X i (2*n) D (a^2)

theorem split_low {n X i : ℕ} {D a b : ℤ} (f : Data n X D a b) (hi : i≤n) :
    (3:ℤ)^i*back n X i D a b + b^2 = D^2*(X%3^i : ℕ) := by
  have hh : ((X%3^i:ℕ):ℤ)+3^i*(X/3^i:ℕ)=X := by exact_mod_cast Nat.mod_add_div X (3^i)
  have he : (3:ℤ)^i*3^(n-i)=3^n := by rw [←pow_add, Nat.add_sub_of_le hi]
  unfold back mark
  linear_combination f.square.symm + (a^2*3^n+2*a*b)*he - D^2*hh

theorem split_high {n X i : ℕ} {D a b : ℤ} (f : Data n X D a b) (hi : i≤2*n) :
    (3:ℤ)^i*front n X i D a + b^2 + 2*a*b*3^n = D^2*(X%3^i : ℕ) := by
  have hh : ((X%3^i:ℕ):ℤ)+3^i*(X/3^i:ℕ)=X := by exact_mod_cast Nat.mod_add_div X (3^i)
  have he : (3:ℤ)^i*3^(2*n-i)=(3^n)^2 := by
    rw [←pow_add,Nat.add_sub_of_le hi,mul_comm 2 n,pow_mul]
  unfold front mark
  linear_combination f.square.symm + a^2*he - D^2*hh

theorem scaled {X i : ℕ} {D : ℤ} (hd : 0<D) :
    0≤D^2*(X%3^i:ℕ) ∧ D^2*(X%3^i:ℕ)<(3:ℤ)^i*D^2 := by
  refine ⟨by positivity,?_⟩
  rw [mul_comm _ (D^2)]
  exact mul_lt_mul_of_pos_left (by exact_mod_cast Nat.mod_lt X (show 0<3^i by positivity))
    (by positivity)

theorem low_bounds {n X i : ℕ} {D a b : ℤ} (f : Data n X D a b) (hi : i≤n) :
    -b^2≤back n X i D a b ∧ back n X i D a b<D^2 := by
  have hs := split_low f hi
  have hr := scaled (X:=X) (i:=i) f.pos
  have hp : 0<(3:ℤ)^i := by positivity
  constructor
  · by_contra! h
    have hw := mul_lt_mul_of_pos_left h hp
    have hb := mul_le_mul_of_nonneg_right (show 1≤(3:ℤ)^i by omega) (sq_nonneg b)
    linarith only [hb,hw,hs,hr.1]
  · apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [hs,hr.2,sq_nonneg b]

theorem low_size {n X i : ℕ} {D a b : ℤ} (f : Data n X D a b) (hi : i≤n) :
    |back n X i D a b| < 4*D^2 := by
  obtain ⟨h1,h2⟩ := low_bounds f hi
  have := f.small
  have hs : b^2<D^2 := by nlinarith
  rw [abs_lt]
  have := sq_nonneg b
  omega

theorem high_size {n X i : ℕ} {D a b : ℤ} (f : Data n X D a b) (hi : n≤i) (hj : i≤2*n) :
    |front n X i D a| < 4*D^2 := by
  have ht := f.small
  have hb : b^2<D^2 := by nlinarith
  have ha : a^2<D^2 := by linarith only [hb,f.norm,sq_nonneg b]
  have hp : 0<(3:ℤ)^i := by positivity
  have hn : (3:ℤ)^n ≤ 3^i := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hi
  have h1 : -(2*D^2)<2*a*b := by linarith only [ha,hb,sq_nonneg (a+b)]
  have h2 : 2*a*b<2*D^2 := by linarith only [ha,hb,sq_nonneg (a-b)]
  have h3 := mul_lt_mul_of_pos_right h1 (by positivity : 0<(3:ℤ)^n)
  have h4 := mul_lt_mul_of_pos_right h2 (by positivity : 0<(3:ℤ)^n)
  have h5 := mul_le_mul_of_nonneg_left hn (sq_nonneg D)
  have h6 := mul_le_mul_of_nonneg_left (show 1≤(3:ℤ)^i by omega) (sq_nonneg D)
  have hs := split_high f hj
  have hr := scaled (X:=X) (i:=i) f.pos
  rw [abs_lt]
  constructor <;> apply lt_of_mul_lt_mul_left _ hp.le <;>
    linarith only [hs,hr.1,hr.2,h3,h4,h5,h6,hb,sq_nonneg b]

theorem mark_eq {X i j r m n : ℕ} {D P Q : ℤ}
    (hi : i+r≤m) (hj : j+r≤n) (h : chunk X i r=chunk X j r)
    (ha : |mark X i m D P| < 4*D^2) (hb : |mark X j n D Q| < 4*D^2)
    (hr : 8*D^2≤3^r) :
    mark X i m D P=mark X j n D Q := by
  have hc : ((X/3^i:ℕ):ℤ) ≡ (X/3^j:ℕ) [ZMOD 3^r] := by
    have he : X/3^i ≡ X/3^j [MOD 3^r] := h
    exact_mod_cast he
  have hd : (3:ℤ)^r ∣ mark X i m D P - mark X j n D Q := by
    unfold mark
    rw [show P*3^(m-i)-D^2*(X/3^i:ℕ)-(Q*3^(n-j)-D^2*(X/3^j:ℕ))=
      (P*3^(m-i)-Q*3^(n-j))+D^2*((X/3^j:ℕ)-(X/3^i:ℕ):ℤ) by ring]
    exact dvd_add (dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
      (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _))
      (dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp hc) _)
  by_contra hn
  have := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hn)) ((dvd_abs _ _).mpr hd)
  have := abs_sub (mark X i m D P) (mark X j n D Q)
  omega

end HalfRepeat
