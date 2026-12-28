import EarlySite
import Closure

namespace HalfRuns
namespace Early
open _root_.HalfRuns.Cross _root_.HalfRuns.Sharp

theorem fixed_trits {t u X s r : ℕ} (ht : 3≤t) (hu : t<u) (hr : u<2*t)
    (hx : X%27=9) (hm : MirrorDigits (3*u+1) X) (hs : Small t X s) (hw : Small u X r) :
    bit X (2*u)=1 ∧ bit X (2*u+1)=0 ∧ bit X (2*u+2)=0 := by
  have f := (overlapping ht hu hr hx hm hs hw).2.1
  have g := (Inverse.fixed (by omega : 3≤u) hx hm (sign_le hw) f).1
  have ha : X%3^u%27=9 := (Nat.mod_mod_of_dvd X (pow_dvd_pow 3 (by omega : 3≤u))).trans hx
  have hb : block X (u+u) u%27=1 := by omega
  rw [two_mul]
  have h {i : ℕ} (hi : i<u) : bit (block X (u+u) u) i=bit X (u+u+i) := block_bit hi
  rw [← h (by omega : 2<u),← h (by omega : 1<u)]
  have h0 := h (by omega : 0<u)
  rw [add_zero] at h0
  rw [← h0]
  norm_num [bit]
  omega

theorem first_exact {t u v X s r : ℕ} (ht : 3≤t) (hu : t<u) (hr : u<2*t)
    (hv : v=2*u+2) (hx : X%27=9) (hm : MirrorDigits (2*v-1) X)
    (hs : Small t X s) (hw : Small u X r) (hk : 5*(3^v)^2≤3*km v X)
    (hk' : km v X<2*(3^v)^2) : Tune.AtSite (2*v) X := by
  obtain ⟨h0,h1,h2⟩ := fixed_trits ht hu hr hx (fun i hi => hm i (by omega)) hs hw
  subst v
  have ha := peel (X:=X) (v:=2*u)
  have hb := peel (X:=X) (v:=2*u+1)
  rw [h0,mul_one] at ha
  rw [h1,mul_zero,add_zero,ha,show 2*u+1+1=2*u+2 by omega] at hb
  have hh := hm (2*u) (by omega)
  have hp : 3^(2*u+2)=3^(2*u)*9 := by rw [pow_add];rfl
  exact exact_site (by omega : 3≤2*u+2) (by omega) hm h2 (by omega) (by omega) hk hk'

/-- Every viable close pair occurs at arbitrarily great heights with the
third negative remainder forcing the first 2 at exactly 2*v. -/
theorem exact_real {t u v : ℕ} (ht : 3≤t) (hu : t<u) (hr : u<2*t)
    (hv : v=2*u+2) (h0 : Inverse.Return t u) (N : ℕ) :
    ∃ h x y s r : ℕ, N≤h ∧ RealFace u h x y ∧ Words.PrimitiveCode (210*h) (x^2) ∧
      Small t (x^2) s ∧ Small u (x^2) r ∧
      5*(3^v)^2≤3*km v (x^2) ∧ km v (x^2)<2*(3^v)^2 ∧
      2*v+1<210*h ∧ Tune.AtSite (2*v) (x^2) := by
  obtain ⟨h,x,y,s,r,i,hn,data,hs,hw,hk,hk',hl,_,_,hi⟩ :=
    Inverse.forbidden_real ht hu hr h0 (by omega : 2*u+2≤v) (by omega) N
  have hx := Grow.short_tail_square data.data.three data.data.nine
  have hh := data.tall
  exact ⟨h,x,y,s,r,hn,data,Words.primitive_of_unique data.data.sums,hs,hw,hk,hk',by omega,
    first_exact ht hu hr hv hx (fun j hj => hi.1 j (by omega)) hs hw hk hk'⟩

end Early
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Early.fixed_trits
#print axioms HalfRuns.Early.first_exact
#print axioms HalfRuns.Early.exact_real
