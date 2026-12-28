import SharpAttain

namespace HalfRuns
namespace Sharp
open Grow Tune

/-- A true short-tail full-order window with legal trits through 3t,
legal initial 1010, and at least one strictly later trit 2. -/
structure RealFace (t h x y : ℕ) : Prop where
  tall : 3*t+8≤h
  data : Strong h x y
  low : MirrorDigits (3*t+1) (x^2)
  top : x^2/3^(210*h-4)=30
  later : ∃ i : ℕ, 3*t<i ∧ i+4<210*h ∧ x^2/3^i%3=2

theorem realize_face {Z t : ℕ} (hz : MirrorDigits (3*t+1) Z) (hl : Z%27=9) (N : ℕ) :
    ∃ h x y : ℕ, N≤h ∧ RealFace t h x y ∧ x^2 ≡ Z [MOD 3^(3*t+1)] := by
  have hi : Interior 30 (3^4) := in_1010 (by decide : 0<3^0)
  obtain ⟨h,x,y,hn,hh,g,he,ht⟩ := strong_squares hl hi (3*t+1) N
  refine ⟨h,x,y,hn,⟨by omega,g,mirror_mod he hz,ht,?_⟩,he⟩
  rcases g.site with hs|hs
  · exact ⟨6*h-2,by omega,by omega,hs⟩
  · exact ⟨6*h-1,by omega,by omega,hs⟩

/-- Neither bound can be tightened even if one assumes actual roots,
both signed and ordinary orders, and a non-extreme leading word.
Each minimum uses its own window. -/
theorem attained_real {t : ℕ} (ht : 3≤t) (N : ℕ) :
    (∃ h x y : ℕ, N≤h ∧ RealFace t h x y ∧ 2*km t (x^2)+9=3*(3^t)^2) ∧
    (∃ h x y : ℕ, N≤h ∧ RealFace t h x y ∧ 2*kp t (x^2)=3*(3^t)^2+15*3^t+18) := by
  constructor
  · obtain ⟨Z,hz,hl,hk⟩ := attained_minus (by decide : 2≤2) ht
    obtain ⟨h,x,y,hn,g,he⟩ := realize_face hz.mirror hl N
    have hv : km t (x^2)=km t Z := he.mul_left ((3^t-1)^2)
    exact ⟨h,x,y,hn,g,by rw [hv];exact hk⟩
  · obtain ⟨Z,hz,hl,hk⟩ := attained_plus (by decide : 2≤2) ht
    obtain ⟨h,x,y,hn,g,he⟩ := realize_face hz.mirror hl N
    have hv : kp t (x^2)=kp t Z := he.mul_left ((3^t+1)^2)
    exact ⟨h,x,y,hn,g,by rw [hv];omega⟩

end Sharp
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Sharp.realize_face
#print axioms HalfRuns.Sharp.attained_real
