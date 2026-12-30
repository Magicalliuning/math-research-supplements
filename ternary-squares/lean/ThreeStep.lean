import TailCarry

namespace HalfRuns
/-!
Three complete legal blocks and one trit, for a denominator dividing
(3^t - 1)^2. All block expressions below have an exact integer sign.
-/
namespace Tail

theorem two_carries {T A B K c : ℤ} (ht : 1<T)
    (ha : 0≤A) (ha' : 2*A<T) (hb : 0≤B) (hb' : 2*B<T)
    (hk : 0<K) (hk' : K≤(T-1)^2)
    (he : K=A+T*(B-2*A)+T^2*c) : c=0 ∨ c=1 := by
  have ht0 : 0≤T := by omega
  have h1 : 0≤c := by
    by_contra! hh
    have hc := mul_le_mul_of_nonneg_left (show c≤ -1 by omega) (sq_nonneg T)
    have hg := mul_le_mul_of_nonneg_left hb'.le ht0
    nlinarith only [ha',hc,hg,he,hk,mul_nonneg ht0 ha,ht]
  have h2 : c≤1 := by
    by_contra! hh
    have hc := mul_le_mul_of_nonneg_left (show 2≤c by omega) (sq_nonneg T)
    have hg := mul_le_mul_of_nonneg_left ha'.le ht0
    nlinarith only [ha,hc,hg,he,hk',mul_nonneg ht0 hb,ht]
  omega

theorem line_case {T A B C D K z : ℤ} (ht : 1<T)
    (ha : 0≤A) (ha' : 2*A<T) (hb : 0≤B) (hb' : 2*B<T)
    (hc : 0≤C) (hc' : 2*C<T) (hk : 0<K) (hk' : K≤(T-1)^2)
    (he : K=A+T*(B-2*A)+T^2*(A+C-2*B+T*(D-2*C+B+3*z))) :
    (A+C=2*B ∧ A≠B) ∨ (A+C=2*B+1 ∧ D-2*C+B+3*z=0) := by
  have small : -T<A+C-2*B ∧ A+C-2*B<T := by omega
  have ht0 : 0≤T := by omega
  let q := D-2*C+B+3*z
  rcases two_carries ht ha ha' hb hb' hk hk' he with h|h
  · have hq : q=0 := by
      change A+C-2*B+T*q=0 at h
      rcases lt_trichotomy q 0 with h1|h1|h1
      · have := mul_le_mul_of_nonneg_left (show q≤ -1 by omega) ht0
        omega
      · exact h1
      · have := mul_le_mul_of_nonneg_left (show 1≤q by omega) ht0
        omega
    rw [h] at he
    change A+C-2*B+T*q=0 at h
    rw [hq,mul_zero] at h
    left
    refine ⟨by omega,?_⟩
    intro hab
    subst B
    nlinarith only [he,hk,mul_le_mul_of_nonneg_right ht.le ha]
  · have hq : q=0 := by
      change A+C-2*B+T*q=1 at h
      rcases lt_trichotomy q 0 with h1|h1|h1
      · have := mul_le_mul_of_nonneg_left (show q≤ -1 by omega) ht0
        omega
      · exact h1
      · have := mul_le_mul_of_nonneg_left (show 1≤q by omega) ht0
        have hz : A=0 := by omega
        rw [show A+C-2*B+T*(D-2*C+B+3*z)=1 from h,hz] at he
        nlinarith only [he,hk',ht,mul_nonneg ht0 hb]
    change A+C-2*B+T*q=1 at h
    rw [hq,mul_zero] at h
    exact .inr ⟨by omega,hq⟩

theorem offset_trit {A B C D z : ℤ} (ha : 3 ∣ A)
    (hd : 0≤D) (hd' : D≤1) (he : A+C=2*B+1)
    (hf : D-2*C+B+3*z=0) : False := by
  omega

theorem three_expand {X T K A B C D r z : ℤ} (ht : 3 ∣ T)
    (hx : X=A+T*B+T^2*C+T^3*D+3*T^3*r) (hk : (T-1)^2*X=K+3*T^3*z) :
    ∃ w : ℤ, K=A+T*(B-2*A)+T^2*(A+C-2*B+T*(D-2*C+B+3*w)) := by
  obtain ⟨d,hd⟩ := ht
  refine ⟨d*(C-2*D+T*D)+r*(T-1)^2-z,?_⟩
  linear_combination -hk + (T-1)^2*hx + T^3*(C-2*D+T*D)*hd

end Tail
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Tail.two_carries
#print axioms HalfRuns.Tail.line_case
#print axioms HalfRuns.Tail.offset_trit
#print axioms HalfRuns.Tail.three_expand
