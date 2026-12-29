import NoMeet
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.GCDMonoid.Nat

namespace HalfRepeat

theorem below {X i n : ℕ} (h : Legal n X) (hi : i≤n) :
    2*(X%3^i)<3^i := by
  induction i with
  | zero => simp [Nat.mod_one]
  | succ i ih =>
    have ht := Nat.mod_add_div (X%(3^i*3)) (3^i)
    rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at ht
    have hh := Nat.mul_le_mul_left (3^i) (h i hi)
    have := ih (by omega)
    rw [pow_succ]
    omega

theorem below_mark {X n i : ℕ} {D a b : ℤ}
    (f : Data n X D a b) (h : Legal n X) (hi : i≤n) :
    2*back n X i D a b < D^2 := by
  have hp : 2*((X%3^i : ℕ):ℤ)<(3:ℤ)^i := by exact_mod_cast below h hi
  have hv := mul_lt_mul_of_pos_left hp (by have := f.pos; positivity : 0<D^2)
  apply lt_of_mul_lt_mul_left _ (show 0≤(3:ℤ)^i by positivity)
  linarith only [hv, split_low f hi,sq_nonneg b]

theorem lower_mark {X n i : ℕ} {D a b : ℤ}
    (f : Data n X D a b) (hi : i≤n) (hi' : 2≤i) :
    -D^2 < 9*back n X i D a b := by
  have hp : (9:ℤ) ≤ 3^i := by
    exact_mod_cast (show 9≤(3:ℕ)^i from Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hi')
  have hh := f.small
  have hb : b^2<D^2 := by nlinarith
  by_contra! hc
  have h0 : back n X i D a b ≤ 0 := by linarith only [hc,sq_nonneg D]
  linarith only [mul_le_mul_of_nonpos_right hp h0,hc,hb,split_low f hi,(scaled (X:=X) (i:=i) f.pos).1]

theorem progression {X n i d : ℕ} {D a b : ℤ}
    (f : Data n X D a b) (hi : i+d≤n) :
    ∃ z : ℤ, 0≤z ∧ (3:ℤ)^d * back n X (i+d) D a b = back n X i D a b + D^2*z := by
  let z := chunk X i d
  have ht := Nat.mod_add_div (X%(3^i*3^d)) (3^i)
  rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self,←pow_add] at ht
  have he : ((X%3^i:ℕ):ℤ)+3^i*(z:ℤ)=((X%3^(i+d):ℕ):ℤ) := by exact_mod_cast ht
  refine ⟨z,by positivity,?_⟩
  have hi' := split_low f hi
  rw [pow_add] at hi'
  apply mul_left_cancel₀ (show (3:ℤ)^i≠0 by positivity)
  linear_combination hi' - split_low f (show i≤n by omega) - D^2*he

theorem step_multiple {D b P M z u : ℤ}
    (h : D ∣ (P-1)*b) (hm : M=D^2) (he : P*u+b^2=M*z) :
    M ∣ P*(u-(M-b^2)-(P-1)*b^2) := by
  have hs : M∣ ((P-1)*b)^2 := by rw [hm]; exact pow_dvd_pow_of_dvd h 2
  rw [show P*(u-(M-b^2)-(P-1)*b^2)=M*(z-P)-((P-1)*b)^2 by linear_combination he]
  exact dvd_sub (dvd_mul_right _ _) hs

theorem lift_multiple {D b : ℤ} {d j : ℕ}
    (h : D∣((3:ℤ)^d-1)*b) :
    D^2 ∣ ((3:ℤ)^(j*d)-1)*b^2 - (j:ℤ)*(3^d-1)*b^2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hs := pow_dvd_pow_of_dvd h 2
    rw [Nat.succ_mul,pow_add,Nat.cast_succ]
    rw [show ((3:ℤ)^(j*d)*3^d-1)*b^2-((j:ℤ)+1)*(3^d-1)*b^2 =
      3^d*((3^(j*d)-1)*b^2-j*(3^d-1)*b^2)+j*((3^d-1)*b)^2 by ring]
    exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_mul_of_dvd_right hs _)

end HalfRepeat
