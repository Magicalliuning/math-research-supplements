import TernaryWindow

namespace HalfRuns
namespace Joint

/-- The low digit block A and two complementary middle blocks B,J.
S is the place value of the leading trit in a block, m=(S-1)/2. -/
structure Frame (T S m A B C J : ℤ) : Prop where
  scale : T=3*S
  large : 3≤S
  half : 2*m+1=S
  low : 0<A
  a : 2*A<T
  b0 : 0≤B
  j0 : 0≤J
  c0 : 0≤C
  c : 2*C<T
  pair : B+J=S+m
  sides : (B≤m ∧ S≤J) ∨ (J≤m ∧ S≤B)
  top : C≤m ∨ S≤C
  same : A+C=2*B → A=B
  flip : A+C=2*J → A=J

def lo (T A : ℤ) := A*(T+1)^2
def hi (T m A : ℤ) := A*(T-1)^2+T*(T+m)

theorem high_less {T S m A : ℤ} (ht : T=3*S) (hs : 3≤S) (hm : 2*m+1=S) (ha : S<A) :
    hi T m A<lo T A := by
  have h := mul_pos (by omega : 0<T) (by omega : 0<4*A-T-m)
  unfold hi lo
  nlinarith only [h]

theorem normalize {T A B C c q : ℤ} (ht : 1<T)
    (ha' : 2*A<T) (hb : 0≤B) (hb' : 2*B<T)
    (hc : 0≤C) (hc' : 2*C<T)
    (h : c=A+C-2*B+T*q) (hl : 0≤c) (hu : c≤A+1)
    (h0 : c=0 → A≠B) (he : A+C=2*B → A=B) :
    (0<c ∧ c=A+C-2*B) ∨ (c=A+1 ∧ C=0 ∧ 2*B+1=T) := by
  rcases lt_trichotomy q 0 with hq|hq|hq
  · have h1 := mul_le_mul_of_nonneg_left (show q≤ -1 by omega) (show 0≤T by omega)
    omega
  · rw [hq,mul_zero,add_zero] at h
    left
    exact ⟨by omega,h⟩
  · have h1 := mul_le_mul_of_nonneg_left (show 1≤q by omega) (show 0≤T by omega)
    right
    omega

theorem down {T A B c X : ℤ} (ht : 1<T)
    (ha : 0<A) (ha' : 2*A<T) (hb : 0≤B) (hb' : 2*B<T)
    (hx : 0<X) (hl : X≤lo T A)
    (he : X=A+T*(B-2*A)+T^2*c) :
    0≤c ∧ c≤A+1 ∧ (c=0 → A≠B) := by
  have h1 := mul_le_mul_of_nonneg_left ha'.le (by omega : 0≤T)
  have h2 := mul_le_mul_of_nonneg_left hb'.le (by omega : 0≤T)
  have h3 := mul_nonneg (by omega : 0≤T) ha.le
  have h4 := mul_nonneg (by omega : 0≤T) hb
  unfold lo at hl
  refine ⟨?_,?_,?_⟩
  · by_contra! hh
    have hx' := mul_le_mul_of_nonneg_left (by omega : c≤ -1) (sq_nonneg T)
    nlinarith only [hx',he,hx,h2,h3,ha',ht]
  · by_contra! hh
    have hx' := mul_le_mul_of_nonneg_left (by omega : A+2≤c) (sq_nonneg T)
    have hx'' := mul_pos (by omega : 0<T) (by omega : 0<T-2*A)
    nlinarith only [hx',hx'',he,hl,h4]
  · rintro hc hv
    rw [hc,← hv] at he
    nlinarith only [he,hx,mul_pos (by omega : 0<T-1) ha]

theorem up {T A B J d Y : ℤ} (ht : 1<T)
    (ha' : 2*A<T) (hb : 0≤B) (hb' : 2*B<T)
    (hj : 2*J+2*B+1=T)
    (hy : 0<Y) (hl : Y≤lo T A)
    (he : Y=A+T*(B+2*A)+T^2*(d-1)) :
    0≤d ∧ d≤A+1 ∧ (d=0 → A≠J) ∧ (d=A+1 → B=0 ∧ Y=lo T A) := by
  have h1 := mul_le_mul_of_nonneg_left ha'.le (by omega : 0≤T)
  have h2 := mul_le_mul_of_nonneg_left hb'.le (by omega : 0≤T)
  have h3 := mul_nonneg (by omega : 0≤T) hb
  unfold lo at hl ⊢
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! hh
    have hy' := mul_le_mul_of_nonneg_left (by omega : d-1≤ -2) (sq_nonneg T)
    nlinarith only [hy',he,hy,h1,h2,ha',ht]
  · by_contra! hh
    have hy' := mul_le_mul_of_nonneg_left (by omega : A+1≤d-1) (sq_nonneg T)
    nlinarith only [hy',he,hl,h3,ht]
  · rintro hd hv
    rw [hd] at he
    have h5 : B+2*A+1≤T := by omega
    nlinarith only [he,hy,ha',ht,mul_le_mul_of_nonneg_left h5 (by omega : 0≤T)]
  · intro hd
    rw [hd] at he
    have h0 : B=0 := by
      by_contra hh
      nlinarith only [he,hl,mul_pos (by omega : 0<T) (by omega : 0<B)]
    rw [h0] at he
    exact ⟨h0,by rw [he];ring⟩

end Joint
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Joint.high_less
#print axioms HalfRuns.Joint.normalize
#print axioms HalfRuns.Joint.down
#print axioms HalfRuns.Joint.up
