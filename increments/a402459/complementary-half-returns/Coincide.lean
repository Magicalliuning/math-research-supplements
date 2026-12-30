import Unit

namespace HalfRepeat
open TernaryGap

theorem equal_level {X n t : ℕ} {D a b E : ℤ} (f : Data n X D a b)
    (hs : 3*D^2<4*b^2) (hy : D∣b*3^n+a)
    (he : Side t E) (hd : D∣E*b)
    (hn : n=3*t) : False := by
  have hp : (3:ℤ)^n=((3:ℤ)^t)^3 := by rw [hn,mul_comm,pow_mul]
  rcases cubic_sign he with hu|hu
  · apply excludes_half f hs hy
    rw [hp]
    exact hd.trans (mul_dvd_mul hu (dvd_refl _))
  have hr : D∣((3:ℤ)^n+1)*b := by rw [hp]; exact hd.trans (mul_dvd_mul hu (dvd_refl _))
  have hf : D∣b-a := by
    rw [show b-a=(3^n+1)*b-(b*3^n+a) by ring]
    exact dvd_sub hr hy
  obtain ⟨z,hz⟩ := hf
  have hh := f.small
  have hD := f.pos
  have ha : -b<a ∧ a<b := by constructor <;> nlinarith [f.norm]
  have hz' : z=1 := by
    have h1 : 0<z := pos_of_mul_pos_right (by omega : 0<D*z) hD.le
    have h2 : z<2 := lt_of_mul_lt_mul_left (by linarith : D*z<D*2) hD.le
    omega
  rw [hz',mul_one] at hz
  have ht : D*(4*b-3*D)=0 := by linear_combination f.norm-2*(b+a-D)*hz
  have hh' := (mul_eq_zero.mp ht).resolve_left hD.ne'
  nlinarith

theorem early_level {X n t y : ℕ} {D a b E p : ℤ} (f : Data n X D a b)
    (hs : 3*D^2<4*b^2) (hy : D*y=b*3^n+a)
    (he : Near y t E p) (hp : 0<E) (hd : E*a=D*p)
    (hn : n+2≤3*t) : False := by
  obtain ⟨u,hu⟩ := he.2.2
  have hD := f.pos
  have h0 := f.small
  have ha : D<2*|a| ∧ 4*|a|<3*D := by
    have := sq_abs a
    have := abs_nonneg a
    constructor <;> nlinarith [f.norm]
  have h1 := congrArg (fun z : ℤ => |z|) hd
  rw [abs_mul,abs_mul,abs_of_pos hp,abs_of_pos hD] at h1
  have h2 : E<2*|p| ∧ 4*|p|<3*E := by
    constructor <;> apply lt_of_mul_lt_mul_left _ hD.le <;>
      linarith only [h1,mul_lt_mul_of_pos_left ha.1 hp,mul_lt_mul_of_pos_left ha.2 hp]
  have h3 : D*((3:ℤ)^t)^3*u=E*b*3^n := by
    linear_combination E*hy-D*hu+hd
  have h4 : (9:ℤ)*3^n≤((3:ℤ)^t)^3 := by
    rw [←pow_mul,mul_comm t 3,show (9:ℤ)*3^n=3^(n+2) by rw [pow_add];ring]
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hn
  have h5 : 0<u := pos_of_mul_pos_right (by rw [h3];have := h0.1;positivity) (by positivity)
  have h6 : 9*u<E := by
    apply lt_of_mul_lt_mul_left _ (show 0≤D*3^n by positivity)
    linarith only [h3,mul_le_mul_of_nonneg_right h4 (show 0≤D*u by positivity),
      mul_lt_mul_of_pos_right h0.2 (show 0<E*3^n by positivity)]
  have h7 : E∣p+u ∨ E∣p-u := by
    rcases cubic_sign he.1 with hd'|hd'
    · left
      rw [show p+u=E*y-(((3:ℤ)^t)^3-1)*u by linarith only [hu]]
      exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left hd' _)
    · right
      rw [show p-u=E*y-(((3:ℤ)^t)^3+1)*u by linarith only [hu]]
      exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left hd' _)
  rw [abs_eq_max_neg] at h2
  rcases h7 with h|h
  · have := Int.le_of_dvd (abs_pos.mpr (by omega : p+u≠0)) ((dvd_abs _ _).mpr h)
    rw [abs_eq_max_neg] at this
    omega
  · have := Int.le_of_dvd (abs_pos.mpr (by omega : p-u≠0)) ((dvd_abs _ _).mpr h)
    rw [abs_eq_max_neg] at this
    omega

end HalfRepeat
