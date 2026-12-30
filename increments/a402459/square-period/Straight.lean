import Steps

namespace HalfRepeat

theorem no_wrap {P M u v e z : ℤ}
    (hp : 1≤P) (hm : 0<M) (hu : 2*u<M) (hv : 2*v<M) (hu' : -M<9*u)
    (he : 2*e<M) (he' : -13*M<36*e)
    (hz : 0≤z) (h : P*v=u+M*z) (hc : M∣v-u-e) : v=u+e := by
  have h1 : -M<2*(v-u) := by
    apply lt_of_mul_lt_mul_left _ (show 0≤P by omega)
    have := mul_nonneg (show 0≤P-1 by omega) (show 0≤M-2*u by omega)
    linarith only [h,hm,this,mul_nonneg hm.le hz]
  obtain ⟨k,hk⟩ := hc
  rcases lt_trichotomy k 0 with hn|hn|hn
  · have := mul_le_mul_of_nonneg_left (show k≤ -1 by omega) hm.le
    omega
  · rw [hn,mul_zero] at hk
    omega
  · have := mul_le_mul_of_nonneg_left (show 1≤k by omega) hm.le
    omega

theorem diff_dvd {M P B u v e z j : ℤ}
    (h0 : M∣e-(P-1)*B) (hs : M∣(P-1)^2*B)
    (hu : u=M-B+j*e) (hv : P*v=u+M*z) : M ∣ P*(v-u-e) := by
  rw [show P*(v-u-e)=M*(z-P+1) - (P+j*(P-1))*(e-(P-1)*B) -
      (j+1)*((P-1)^2*B) by linear_combination hv-(P-1)*hu]
  exact dvd_sub (dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right h0 _))
    (dvd_mul_of_dvd_right hs _)

theorem straight {X n d : ℕ} {D a b : ℤ}
    (f : Data n X D a b) (h : Legal n X)
    (hb : 3*D^2<4*b^2) (hd : 2≤d) (hd' : d≤n)
    (hr : D∣((3:ℤ)^d-1)*b) :
    ∃ e : ℤ, D^2∣e-(3^d-1)*b^2 ∧
      ∀ j : ℕ, 0<j → j*d≤n →
        back n X (j*d) D a b = D^2-b^2+j*e := by
  let e := back n X d D a b - (D^2-b^2)
  have hD := f.pos
  have hm : 0<D^2 := by positivity
  have hs : b^2<D^2 := by have := f.small; nlinarith
  have he : D^2∣e-(3^d-1)*b^2 :=
    cancel (unit_sq f.unit) (step_multiple hr rfl (split_low f hd'))
  have hsq : D^2∣((3:ℤ)^d-1)^2*b^2 := by rw [←mul_pow];exact pow_dvd_pow_of_dvd hr 2
  have e1 : 2*e<D^2 := by unfold e;have := below_mark f h hd';omega
  have e2 : -13*D^2<36*e := by unfold e;have := lower_mark f hd' hd;omega
  refine ⟨e,he,?_⟩
  intro j
  induction j with
  | zero => omega
  | succ j ih =>
    intro _ hj
    rcases Nat.eq_zero_or_pos j with h0|h0
    · subst j
      simp only [zero_add,one_mul,Nat.cast_one]
      unfold e
      ring
    rw [Nat.succ_mul] at hj ⊢
    have h1 : j*d≤n := by omega
    have h2 : 2≤j*d := hd.trans (Nat.le_mul_of_pos_left d h0)
    obtain ⟨z,hz,hz'⟩ := progression f hj
    have hh := diff_dvd he hsq (ih h0 h1) hz'
    have hdv := cancel (unit_sq f.unit) hh
    have h3 : 1≤(3:ℤ)^d := by
      have : 0<(3:ℤ)^d := by positivity
      omega
    rw [no_wrap h3 hm (below_mark f h h1) (below_mark f h hj) (lower_mark f h1 h2)
      e1 e2 hz hz' hdv,ih h0 h1,Nat.cast_succ]
    ring

end HalfRepeat
