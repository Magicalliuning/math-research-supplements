import JointBound

namespace HalfRuns
namespace Joint
open Sharp

theorem legal_target {t A : ℕ} (ht : 2≤t) (ha : Legal t A) : Legal (3*t) (target t A) := by
  unfold target
  split
  · exact ha.pad (by omega)
  · have h1 : Legal t (half t) := (legal_ones (t-1)).pad (by omega)
    have h2 : Legal t (lead t) := legal_power (by omega : t-1<t)
    have h3 := (ha.join h1).join h2
    rw [pow_add 3 t t,← pow_two] at h3
    rw [show 3*t=t+t+t by omega]
    exact h3

theorem target_low {t A : ℕ} (ha : A<3^t) : target t A%3^t=A := by
  unfold target
  split
  · exact Nat.mod_eq_of_lt ha
  · rw [show A+3^t*half t+(3^t)^2*lead t=A+3^t*(half t+3^t*lead t) by ring,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]

theorem score_equal {t X Y : ℕ} (he : X%3^(3*t)=Y%3^(3*t)) : score t X=score t Y := by
  have h : X ≡ Y [MOD 3^(3*t)] := he
  unfold score
  exact congrArg₂ max (show minus t X=minus t Y from h.mul_left ((3^t-1)^2))
    (show plus t X=plus t Y from h.mul_left ((3^t+1)^2))

theorem reduced_le {Z K n : ℕ} {Y r : ℤ} (hy : 0≤Y) (hk : Y≤K)
    (h : (Z:ℤ)=Y+(n:ℤ)*r) : Z%n≤K := by
  have he : Z ≡ Y.toNat [MOD n] := by
    rw [Nat.modEq_iff_dvd,Int.toNat_of_nonneg hy]
    exact ⟨-r,by rw [h];ring⟩
  change Z%n=Y.toNat%n at he
  exact (he.trans_le (Nat.mod_le _ _)).trans (by omega)

theorem upper_m {T S m A : ℤ} (h : 2*m+1=S) :
    (T-1)^2*(A+T*m+T^2*S)=hi T m A+T^3*(m-2*S+T*S) := by
  unfold hi
  linear_combination -T^2*h

theorem upper_p {T S m A : ℤ} (ht : T=3*S) (hs : 3≤S) (hm : 2*m+1=S)
    (ha : S<A) (ha' : 2*A<T) :
    ∃ Y r : ℤ, 0≤Y ∧ Y≤hi T m A ∧ (T+1)^2*(A+T*m+T^2*S)=Y+T^3*r := by
  let Y := A+T*(m+2*A)+T^2*(A-S-1)
  refine ⟨Y,m+2*S+T*S+1,?_,?_,?_⟩
  · have h1 : 0≤T := by omega
    have h2 : 0≤m+2*A := by omega
    have h3 : 0≤A-S-1 := by omega
    have h4 : 0≤A := by omega
    unfold Y
    positivity
  · have h1 : 0<T := by omega
    have h2 := mul_nonneg (by omega : 0≤S) (sq_nonneg T)
    have h3 := mul_le_mul_of_nonneg_left ha'.le h1.le
    unfold hi Y
    nlinarith only [h2,h3]
  · unfold Y
    linear_combination -T^2*ht+T^2*hm

end Joint
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Joint.legal_target
#print axioms HalfRuns.Joint.target_low
#print axioms HalfRuns.Joint.score_equal
#print axioms HalfRuns.Joint.reduced_le
#print axioms HalfRuns.Joint.upper_m
#print axioms HalfRuns.Joint.upper_p
