import TernaryWindow

namespace HalfRuns
namespace Sharp

theorem determine {d X Y M w : ℤ} (hd : 0<d) (hx : 0≤X) (hm : X<M)
    (hy : 0≤Y) (hu : Y<d*M) (h : d*X=Y+d*M*w) : d*X=Y := by
  have h1 := mul_nonneg hd.le hx
  have h2 := mul_lt_mul_of_pos_left hm hd
  have h3 : 0<d*M := by omega
  rcases lt_trichotomy w 0 with hw|hw|hw
  · have h4 := mul_le_mul_of_nonneg_left (show w≤ -1 by omega) h3.le
    omega
  · rw [hw,mul_zero,add_zero] at h
    exact h
  · have h4 := mul_le_mul_of_nonneg_left (show 1≤w by omega) h3.le
    omega

theorem exact_minus {T R A B C K z : ℤ}
    (hr : 9≤R) (ht : 3*R≤T) (ha : 2*A+R=T) (hb : 2*B+R+1=2*A)
    (hc : C+R=A+1) (ha3 : 3 ∣ A) (hr3 : 3 ∣ R)
    (hk : 0≤K) (hk' : K<3*T^3)
    (he : K=A+T*(B-2*A)+T^2*(A+C-2*B+T*(1-2*C+B+3*z))) :
    2*K+R=3*T^2 := by
  have hc2 : A+C-2*B=2 := by omega
  have h3 : 3 ∣ 1-2*C+B+3*z := by omega
  obtain ⟨w,hw⟩ := h3
  rw [hc2,hw] at he
  have ht0 : 0≤T := by omega
  have h1 := mul_nonneg (by omega : 0≤T-1) ht0
  have h2 := mul_nonneg (by omega : 0≤T-1) (sq_nonneg T)
  have hv : 2*K=(3*T^2-R)+2*(3*T^3)*w := by
    have h4 := congrArg (fun i => T*i) hb
    have h5 := congrArg (fun i => T*i) ha
    nlinarith only [he,h4,h5,ha]
  have h6 : 0≤3*T^2-R := by nlinarith only [h1,ht,hr]
  have h7 : 3*T^2-R<2*(3*T^3) := by nlinarith only [h2,hr,sq_nonneg T]
  have h8 := determine (by decide : (0:ℤ)<2) hk hk' h6 h7 hv
  omega

theorem exact_plus {T R B C K z : ℤ}
    (hr : 9≤R) (ht : 3*R≤T) (hb : 6*B+7*R=3*T)
    (hc : 3*C=4*R+3) (hr9 : 9 ∣ R) (ht3 : 3 ∣ T)
    (hk : 0≤K) (hk' : K<3*T^3)
    (he : K=R+T*(B+2*R)+T^2*(R+C+2*B+T*(2*C+B+3*z))) :
    6*K=9*T^2+5*R*T+6*R := by
  have hc2 : R+C+2*B=T+1 := by omega
  have h3 : 3 ∣ 1+2*C+B+3*z := by omega
  obtain ⟨w,hw⟩ := h3
  have he' : 2*C+B+3*z=3*w-1 := by omega
  rw [hc2,he'] at he
  have ht0 : 0≤T := by omega
  have h1 := mul_nonneg (by omega : 0≤T-1) ht0
  have h2 := mul_nonneg (by omega : 0≤T-1) (sq_nonneg T)
  have h3 := mul_le_mul_of_nonneg_right ht ht0
  have hv : 6*K=(9*T^2+5*R*T+6*R)+6*(3*T^3)*w := by
    have h4 := congrArg (fun i => T*i) hb
    nlinarith only [he,h4]
  have h6 : 0≤9*T^2+5*R*T+6*R := by
    have h0 : 0<R := by omega
    positivity
  have h7 : 9*T^2+5*R*T+6*R<6*(3*T^3) := by nlinarith only [h1,h2,h3,ht,hr]
  exact determine (by decide : (0:ℤ)<6) hk hk' h6 h7 hv

end Sharp
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Sharp.determine
#print axioms HalfRuns.Sharp.exact_minus
#print axioms HalfRuns.Sharp.exact_plus
