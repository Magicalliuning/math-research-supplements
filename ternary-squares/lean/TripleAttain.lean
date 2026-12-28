import ExtendWord
import BorderGap

namespace HalfRuns
namespace Inverse
open Cross Sharp

theorem splice {X t u v s r : ℕ} (ht : 3≤t) (hu : t<u) (hr : u<2*t)
    (hv : v=2*u+t) (hx : X%27=9) (hm : MirrorDigits (3*u+1) X)
    (hs : Small t X s) (hw : Small u X r) :
    continued X v s ≡ X [MOD 3^(3*u+1)] := by
  obtain ⟨h,g,_⟩ := overlapping ht hu hr hx hm hs hw
  apply agrees (by omega) (by omega) (by omega) hm
  intro i hi
  have h1 := h i (by omega)
  have h2 := g (i+t) (by omega)
  have h3 := g (i+t+u) (by omega)
  rw [one,if_neg (by omega),add_zero] at h1
  rw [one,if_neg (by omega),show head 1 (i+t)=0 by unfold head;split_ifs<;>omega] at h2
  rw [one,if_neg (by omega),show head 1 (i+t+u)=0 by unfold head;split_ifs<;>omega,
    show i+t+u+u=i+v by omega] at h3
  omega

theorem at_min {X t u v s r : ℕ} (ht : 3≤t) (hu : t<u) (hr : u<2*t)
    (hv : v=2*u+t) (hx : X%27=9) (hm : MirrorDigits (3*u+1) X)
    (hs : Small t X s) (hw : Small u X r) :
    ∃ Z : ℕ, Z%27=9 ∧ MirrorDigits (3*v+1) Z ∧
      Small t Z s ∧ Small u Z r ∧ Small v Z s ∧ Z ≡ X [MOD 3^(3*u+1)] := by
  let Z := continued X v s
  have he : Z ≡ X [MOD 3^(3*u+1)] := splice ht hu hr hv hx hm hs hw
  have hz : Z%27=9 := Eq.trans (he.of_dvd (pow_dvd_pow 3 (by omega : 3≤3*u+1))) hx
  obtain ⟨hf,hg⟩ := next_law (X:=X) (s:=s) (by omega : 3≤v)
  refine ⟨Z,hz,hf,(small_congr (he.of_dvd (pow_dvd_pow 3 (by omega : 3*t+1≤3*u+1)))).mpr hs,
    (small_congr he).mpr hw,?_,he⟩
  apply (param_values (by omega) hz hf (sign_le hs) hg).mpr
  by_cases ha : s=0
  · exact Or.inl ha
  have hs1 := sign_le hs
  have h0 := (overlapping ht hu hr hx hm hs hw).1 0 (by omega)
  have h1 : bit X 0=0 := by simp [bit];omega
  rw [zero_add,h1,zero_add,head,if_pos rfl,one,if_neg (by omega)] at h0
  have h2 : bit X t≤1 := mirror_iff.mp hm _ (by omega)
  have h3 : bit Z t=bit X t := by
    rw [← low_bit (by omega : t<3*u+1),show Z%3^(3*u+1)=X%3^(3*u+1) from he,low_bit (by omega)]
  exact Or.inr (not_top (by omega) hz hf ht (by omega) (by omega : bit Z t=0))

/-- Every viable pair admits a third return at the first possible
length, in the direction of the first one. The later 2 is retained. -/
theorem triple_real {t u : ℕ} (ht : 3≤t) (hu : t<u) (hr : u<2*t) (N : ℕ) :
    (∃ h x y s r : ℕ, N≤h ∧ RealFace (2*u+t) h x y ∧
      Small t (x^2) s ∧ Small u (x^2) r ∧ Small (2*u+t) (x^2) s) ↔
    3*t<2*u ∧ Nat.Coprime t u ∧ Okay t u := by
  constructor
  · rintro ⟨h,x,y,s,r,_,f,hs,hw,_⟩
    exact viable ht hu hr ⟨x^2,s,r,Grow.short_tail_square f.data.three f.data.nine,
      fun i hi => f.low i (by omega),hs,hw⟩
  · rintro ⟨h1,h2,h3⟩
    obtain ⟨X,s,r,hx,hm,hs,hw⟩ := (classification ht hu hr.le).mpr ⟨h1,hr,h2,h3⟩
    obtain ⟨Z,hz,hf,ha,hb,hc,_⟩ := at_min ht hu hr rfl hx hm hs hw
    obtain ⟨h,x,y,hn,f,he⟩ := realize_face hf hz N
    exact ⟨h,x,y,s,r,hn,f,
      (small_congr (he.of_dvd (pow_dvd_pow 3 (by omega : 3*t+1≤3*(2*u+t)+1)))).mpr ha,
      (small_congr (he.of_dvd (pow_dvd_pow 3 (by omega : 3*u+1≤3*(2*u+t)+1)))).mpr hb,
      (small_congr he).mpr hc⟩

end Inverse
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Inverse.splice
#print axioms HalfRuns.Inverse.at_min
#print axioms HalfRuns.Inverse.triple_real
