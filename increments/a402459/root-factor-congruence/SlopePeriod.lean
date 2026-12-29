import SlopeColumns

namespace TwoPowers

theorem baseline {t : ℕ} (ht : 0<t) (he : (3:ℤ)^t%8=1) (k : ℕ) :
    ∃ B : ℤ, 8 ∣ B ∧ 0≤B ∧ B<3*3^k ∧ (3:ℤ)^k ∣ (1+3^t)*B+1 := by
  have ht3 := (small_power ht).1
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hk : 0<(3:ℤ)^k := by positivity
    rcases le_or_gt k t with hl|hl
    · obtain ⟨q,hq⟩ := pow_dvd_pow (3:ℤ) hl
      rcases parity k with h|h
      · refine ⟨3^k-1,by omega,by omega,by omega,q*(3^k-1)+1,?_⟩
        rw [hq]
        ring
      · refine ⟨3*3^k-1,by omega,by omega,by omega,q*(3*3^k-1)+3,?_⟩
        rw [hq]
        ring
    rcases le_or_gt k (2*t) with hs|hs
    · have hh : (3:ℤ)^t≤3^k := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hl.le
      refine ⟨3^t-1,by omega,by omega,by omega,?_⟩
      rw [show (1+(3:ℤ)^t)*(3^t-1)+1=3^(2*t) by rw [mul_comm 2 t,pow_mul];ring]
      exact pow_dvd_pow _ hs
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hs.le
    obtain ⟨B,hb,h0,h1,q,hq⟩ := ih j (by omega)
    refine ⟨3^t-1+(3^t)^2*B,dvd_add (by omega) (dvd_mul_of_dvd_right hb _),
      add_nonneg (by omega) (by positivity),?_,q,?_⟩
    · rw [hj,pow_add,mul_comm 2 t,pow_mul]
      have := mul_le_mul_of_nonneg_left (show B+1≤3*3^j by omega) (sq_nonneg ((3:ℤ)^t))
      nlinarith
    · rw [hj,pow_add,mul_comm 2 t,pow_mul]
      linear_combination ((3:ℤ)^t)^2*hq

theorem larger_even {t w X : ℕ} (ht : 0<t) (hw : 0<w) (hlt : t<w)
    (he : (3:ℤ)^t%8=1) (h : legal (2*t+(t+w+1)) X)
    (hm : (3:ℤ)^(2*t+(t+w+1)) ∣ test (3^t) (3^w) X) : False := by
  let T := (3:ℤ)^t
  let W := (3:ℤ)^w
  have ht3 : 3≤T := (small_power ht).1
  have hw3 : 3≤W := (small_power hw).1
  obtain ⟨b,hb⟩ := (small_power ht).2
  obtain ⟨a,ha⟩ := factor hlt
  change W=3*T*a at ha
  change T=3*b at hb
  obtain ⟨B,h8,h0,h1,z,hz⟩ := baseline ht he (t+w+1)
  rw [pow_succ,pow_add] at h1 hz
  change B<3*(T*W*3) at h1
  change (1+T)*B+1=T*W*3*z at hz
  let C := B+16*T*W-2*(T-1)*W
  apply level t w ht hw X h hm (k:=t+w+1) (C:=C) le_rfl
  · have hd : 8 ∣ T-1 := by change T%8=1 at he;omega
    exact dvd_sub (dvd_add h8 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _)
  · rw [pow_succ,pow_add]
    change 4*(T*W*3)≤C
    unfold C
    nlinarith
  · rw [pow_succ,pow_add]
    change C<8*(T*W*3)
    unfold C
    nlinarith
  · rw [pow_succ,pow_add]
    refine ⟨(1+T*W)*z+5+14*b+16*b*W+14*b*T*W+2*T*a+a,?_⟩
    change (1+T)*(1+T*W)*C+(W-1)^2=T*W*3*_
    unfold C
    linear_combination (1+T*W)*hz+T*W*(14+16*W+14*T*W)*hb+(2*T*W+W)*ha

theorem equal_even {t X : ℕ} (ht : 0<t) (hh : t%2=0) (he : (3:ℤ)^t%8=1)
    (h : legal (2*t+(t+t+1)) X)
    (hm : (3:ℤ)^(2*t+(t+t+1)) ∣ test (3^t) (3^t) X) : False := by
  let T := (3:ℤ)^t
  have ht3 : 3≤T := (small_power ht).1
  obtain ⟨b,hb⟩ := pow_dvd_pow (3:ℤ) (show 2≤t by omega)
  change T=9*b at hb
  apply level t t ht ht X h hm (k:=t+2) (C:=57*T-1) (by omega)
  · change T%8=1 at he;omega
  · rw [pow_add]; change 4*(T*9)≤_;omega
  · rw [pow_add]; change _ < 8*(T*9);omega
  · rw [pow_add]
    refine ⟨6+b*(57+56*T+57*T^2),?_⟩
    change (1+T)*(1+T*T)*(57*T-1)+(T-1)^2=T*9*_
    linear_combination T*(57+56*T+57*T^2)*hb

end TwoPowers
