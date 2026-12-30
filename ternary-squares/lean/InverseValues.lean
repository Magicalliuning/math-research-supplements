import TernaryWindow

namespace HalfRuns
namespace Inverse

theorem minus_value {T A B C D w K : ℤ} (ht : 27≤T) (ha : 9≤A)
    (ha' : 2*A+9≤T) (hb : B+5=A) (hc : C+8=A) (hd : D=1) (hv : 3 ∣ A)
    (hk : 0≤K) (hk' : K<3*T^3)
    (he : K=A+T*(B-2*A)+T^2*(A+C-2*B+T*(D-2*C+B+3*w))) :
    K<2*T^2 ∧ K=2*T^2-(T-1)*A-5*T := by
  have h0 : 0<T := by omega
  have h1 := mul_pos h0 (by omega : 0<2*T-A-5)
  have h2 := mul_pos (by omega : 0<T-1) (by omega : 0<A)
  have h3 : 0≤2*T^2-(T-1)*A-5*T := by nlinarith only [h1,ha]
  have h4 : 2*T^2-(T-1)*A-5*T<2*T^2 := by nlinarith only [h2,ht]
  have h5 := mul_pos (sq_pos_of_pos h0) (by omega : 0<3*T-2)
  have h6 : 2*T^2<3*T^3 := by nlinarith only [h5]
  have hh : K=2*T^2-(T-1)*A-5*T+T^3*(D-2*C+B+3*w) := by
    rw [he,show C=A-8 by omega,show B=A-5 by omega]
    ring
  have hv' : 3 ∣ D-2*C+B+3*w := by omega
  have hz : D-2*C+B+3*w=0 := by
    have h7 := pow_pos h0 3
    by_contra hn
    rcases lt_or_gt_of_ne hn with hu|hu
    · have h8 := mul_le_mul_of_nonneg_left (show D-2*C+B+3*w≤ -3 by omega) h7.le
      omega
    · have h8 := mul_le_mul_of_nonneg_left (show 3≤D-2*C+B+3*w by omega) h7.le
      omega
  rw [hz,mul_zero,add_zero] at hh
  exact ⟨hh.trans_lt h4,hh⟩

theorem plus_value {T A B C D w K : ℤ} (ht : 27≤T) (ha : 9≤A)
    (ha' : 2*A+9≤T) (hb : 2*B+2*A=T+9) (hc : C+8=A) (hd : D=0)
    (hv : 3 ∣ A) (ht' : 3 ∣ T) (hk : 0≤K) (hk' : K<3*T^3)
    (he : K=A+T*(B+2*A)+T^2*(A+C+2*B+T*(D+2*C+B+3*w))) :
    (K<2*T^2 ↔ 2*A+9<T) ∧ 2*K=3*T^2+9*T+2*(T+1)*A := by
  have h0 : 0<T := by omega
  have h2 := mul_le_mul_of_nonneg_left ha' (show 0≤T+1 by omega)
  have h3 : 0≤3*T^2+9*T+2*(T+1)*A := by positivity
  have h5 := mul_pos (sq_pos_of_pos h0) (by omega : 0<T-1)
  have h4 : 3*T^2+9*T+2*(T+1)*A<6*T^3 := by nlinarith only [h2,h5,ht]
  have hh : 2*K=3*T^2+9*T+2*(T+1)*A+2*T^3*(D+2*C+B+3*w+1) := by
    linear_combination 2*he+(T+2*T^2)*hb+2*T^2*hc
  have hv' : 3 ∣ D+2*C+B+3*w+1 := by omega
  have hz : D+2*C+B+3*w+1=0 := by
    have h7 : 0<2*T^3 := by positivity
    by_contra hn
    rcases lt_or_gt_of_ne hn with hu|hu
    · have h8 := mul_le_mul_of_nonneg_left (show D+2*C+B+3*w+1≤ -3 by omega) h7.le
      omega
    · have h8 := mul_le_mul_of_nonneg_left (show 3≤D+2*C+B+3*w+1 by omega) h7.le
      omega
  rw [hz,mul_zero,add_zero] at hh
  refine ⟨?_,hh⟩
  constructor
  · intro hl
    by_contra! hn
    have h6 := mul_le_mul_of_nonneg_left hn h0.le
    nlinarith only [h6,hh,ha,hl]
  · intro hl
    have h6 := mul_le_mul_of_nonneg_left (show 2*A+9+1≤T by omega) h0.le
    nlinarith only [h6,hh,ha']

end Inverse
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Inverse.minus_value
#print axioms HalfRuns.Inverse.plus_value
