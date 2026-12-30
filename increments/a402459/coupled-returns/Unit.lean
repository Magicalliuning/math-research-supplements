import Period
import Separation

namespace HalfRepeat
open TernaryGap

theorem cubic_sign {t : ℕ} {E : ℤ} (he : Side t E) :
    E∣((3:ℤ)^t)^3-1 ∨ E∣((3:ℤ)^t)^3+1 := by
  rcases he with rfl|rfl
  · exact .inl ⟨((3:ℤ)^t)^2+3^t+1,by ring⟩
  · exact .inr ⟨((3:ℤ)^t)^2-3^t+1,by ring⟩

theorem no_eight {X n : ℕ} {D a b : ℤ} (f : Data n X D a b)
    (hs : 3*D^2<4*b^2) (hy : D∣b*3^n+a) (he : D∣8*b) : False := by
  have ha : D∣8*a := by
    rw [show 8*a=8*(b*3^n+a)-8*b*3^n by ring]
    exact dvd_sub (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_left he _)
  obtain ⟨z,hz⟩ := he
  obtain ⟨w,hw⟩ := ha
  have hg := f.small
  have hd := f.pos
  have h6 : 6*D<8*b := by nlinarith
  have h1 : 6<z := lt_of_mul_lt_mul_left (by linarith : D*6<D*z) hd.le
  have h2 : z<8 := lt_of_mul_lt_mul_left (by linarith : D*z<D*8) hd.le
  rw [show z=7 by omega] at hz
  have h3 : D^2*(w^2-17)=0 := by
    linear_combination -32*f.norm + (8*b+7*D)*hz - (8*a+D*w)*hw
  have hh := (mul_eq_zero.mp h3).resolve_left (by positivity)
  rcases (show w≤ -5 ∨ -4≤w ∧ w≤4 ∨ 5≤w by omega) with h|h|h <;> nlinarith

theorem neighboring {X n t : ℕ} {D a b E : ℤ} (f : Data n X D a b)
    (hs : 3*D^2<4*b^2) (hy : D∣b*3^n+a)
    (he : Side t E) (hd : D∣E*b)
    (hn : n+1=3*t ∨ n=3*t+1) : False := by
  have hu : D∣((3:ℤ)^(2*(3*t))-1)*b := by
    rw [mul_comm 2 (3*t),pow_mul 3 (3*t),mul_comm 3 t,pow_mul]
    have h1 : E∣(((3:ℤ)^t)^3)^2-1 := by
      rw [show (((3:ℤ)^t)^3)^2-1=(((3:ℤ)^t)^3-1)*(((3:ℤ)^t)^3+1) by ring]
      exact (cubic_sign he).elim (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    exact hd.trans (mul_dvd_mul h1 (dvd_refl _))
  have hv := denominator f hy
  apply no_eight f hs hy
  rcases hn with h|h
  · rw [←h,show 2*(n+1)=2*n+2 by omega,pow_add] at hu
    rw [show 8*b=(3^(2*n)*3^2-1)*b-9*(((3:ℤ)^(2*n)-1)*b) by ring]
    exact dvd_sub hu (dvd_mul_of_dvd_right hv _)
  · rw [h,show 2*(3*t+1)=2*(3*t)+2 by omega,pow_add] at hv
    rw [show 8*b=(3^(2*(3*t))*3^2-1)*b-9*(((3:ℤ)^(2*(3*t))-1)*b) by ring]
    exact dvd_sub hv (dvd_mul_of_dvd_right hu _)

end HalfRepeat
