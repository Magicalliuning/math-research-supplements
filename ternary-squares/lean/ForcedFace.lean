import ForcedK
import PrefixBound
import AtSite

namespace HalfRuns
namespace Inverse
open Cross Sharp

theorem false_face {X t u v s r : ℕ} (ht : 3≤t) (hu : t<u) (hr : u<2*t)
    (hv : 2*u+2≤v) (hf : v<2*u+t) (hx : X%27=9)
    (hm : MirrorDigits (3*u+1) X) (hs : Small t X s) (hw : Small u X r) :
    ∃ Z : ℕ, Z%27=9 ∧ MirrorDigits (2*v-1) Z ∧ Small t Z s ∧ Small u Z r ∧
      5*(3^v)^2≤3*km v Z ∧ km v Z<2*(3^v)^2 ∧ ¬MirrorDigits (3*v+1) Z := by
  let A := X%3^(3*u+1)
  have hA : A ≡ X [MOD 3^(3*u+1)] := Nat.mod_mod _ _
  have ha := fill_zeros (Tune.mirror_mod hA hm)
    (Nat.mod_lt X (by positivity)) (2*v-1)
  obtain ⟨Z,he,h1,h2⟩ := prescribe_k (by omega : 3≤v) A
  have h3 : Z ≡ X [MOD 3^(3*u+1)] := (he.of_dvd (pow_dvd_pow 3 (by omega : 3*u+1≤2*v-1))).trans hA
  have h4 : Z%27=9 := Eq.trans (h3.of_dvd (pow_dvd_pow 3 (by omega : 3≤3*u+1))) hx
  have h5 := (small_congr (h3.of_dvd (pow_dvd_pow 3 (by omega : 3*t+1≤3*u+1)))).mpr hs
  have h6 := (small_congr h3).mpr hw
  refine ⟨Z,h4,Tune.mirror_mod he ha,h5,h6,h1,h2,?_⟩
  intro hl
  have := third_gap ht hu hr (by omega : u<v) h4 hl h5 h6
    (Or.inl ⟨rfl,h2⟩ : Small v Z 0)
  omega

/-- Every allowed close pair has an arbitrarily high full-order example
with a third small residue strictly after the earlier pairwise cutoffs,
yet too early for the three-length bound. The first 2 is localized. -/
theorem forbidden_real {t u v : ℕ} (ht : 3≤t) (hu : t<u) (hr : u<2*t) (h0 : Return t u)
    (hv : 2*u+2≤v) (hf : v<2*u+t) (N : ℕ) :
    ∃ h x y s r i : ℕ, N≤h ∧ RealFace u h x y ∧
      Small t (x^2) s ∧ Small u (x^2) r ∧
      5*(3^v)^2≤3*km v (x^2) ∧ km v (x^2)<2*(3^v)^2 ∧
      2*v-1≤i ∧ i≤3*v ∧ i+1<210*h ∧ Tune.AtSite i (x^2) := by
  obtain ⟨X,s,r,hx,hm,hs,hw⟩ := h0
  obtain ⟨Z,hz,ha,hs',hw',h1,h2,hb⟩ := false_face ht hu hr hv hf hx hm hs hw
  have hi : Tune.Interior 30 (3^4) := Tune.in_1010 (by decide : 0<3^0)
  obtain ⟨h,x,y,hn,hh,g,he,hh'⟩ := Tune.strong_squares hz hi (3*v+1) N
  have hk : km v (x^2)=km v Z := he.mul_left ((3^v-1)^2)
  have hlo := Tune.mirror_mod (he.of_dvd (pow_dvd_pow 3 (by omega : 2*v-1≤3*v+1))) ha
  obtain ⟨i,_,hi',hd,hm'⟩ := g.first
  have hm0 : 2*v-1≤i := by
    by_contra! hi0
    have := mirror_iff.mp hlo _ hi0
    omega
  have hm1 : i≤3*v := by
    by_contra! hi1
    exact hb (Tune.mirror_mod he.symm (fun j hj => hm' j (by omega)))
  have hfu : RealFace u h x y := by
    refine ⟨by omega,g,fun j hj => hlo j (by omega),hh',?_⟩
    rcases g.site with hs0|hs0
    · exact ⟨6*h-2,by omega,by omega,hs0⟩
    · exact ⟨6*h-1,by omega,by omega,hs0⟩
  refine ⟨h,x,y,s,r,i,hn,hfu,
    (small_congr (he.of_dvd (pow_dvd_pow 3 (by omega : 3*t+1≤3*v+1)))).mpr hs',
    (small_congr (he.of_dvd (pow_dvd_pow 3 (by omega : 3*u+1≤3*v+1)))).mpr hw',
    by rwa [hk],by rwa [hk],hm0,hm1,hi',hm',hd⟩

end Inverse
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Inverse.false_face
#print axioms HalfRuns.Inverse.forbidden_real
