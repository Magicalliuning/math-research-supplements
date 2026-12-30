import InverseCarry
import InverseTest
import SharpReal

namespace HalfRuns
namespace Inverse
open Cross Sharp

theorem Param.small_pair {t u a q : ℕ} (p : Param t u a q) (ho : Okay t u) :
    Small t (word u a) (q%2) ∧ Small u (word u a) (a%2) := by
  obtain ⟨hx,h,g⟩ := p.laws
  obtain ⟨hl,hr⟩ := p.limit_pair ho
  have ht := p.three
  have hg := p.gap
  exact ⟨(param_values ht hx (fun i hi => legal u a i (by omega)) (by omega) h).mpr hl,
    (param_values (by omega) hx (legal u a) (by omega) g).mpr hr⟩

/-- Includes both exceptional pairs and all four sign choices.
The upper end u=2t was already excluded by Cross.strict_gap. -/
theorem classification {t u : ℕ} (ht : 3≤t) (hu : t<u) (hr : u≤2*t) :
    Return t u ↔ 3*t<2*u ∧ u<2*t ∧ Nat.Coprime t u ∧ Okay t u := by
  constructor
  · intro h
    have hv : u<2*t := by
      obtain ⟨X,s,r,hx,hm,hs,hw⟩ := h
      exact lt_of_le_of_ne hr (strict_gap ht hu hx hm hs hw).2.1
    obtain ⟨h1,h2,h3⟩ := viable ht hu hv h
    exact ⟨h1,hv,h2,h3⟩
  · rintro ⟨h1,h2,h3,h4⟩
    obtain ⟨a,q,p⟩ := choose ht h1 h2 h3
    obtain ⟨hs,hw⟩ := p.small_pair h4
    exact ⟨word u a,q%2,a%2,p.laws.1,legal u a,hs,hw⟩

/-- A formula in the exponent inverse replaces the check on all 3u+1
digits by an equality of residues whenever two returns are already known. -/
theorem criterion {t u a q X s r : ℕ} (p : Param t u a q) (hc : Nat.Coprime t u)
    (hx : X%27=9) (hs : Small t X s) (hr : Small u X r) :
    MirrorDigits (3*u+1) X ↔ s=q%2 ∧ r=a%2 ∧ X%3^(3*u+1)=word u a := by
  refine ⟨fun hm => p.unique hc hx hm hs hr,?_⟩
  rintro ⟨_,_,hh⟩
  exact Tune.mirror_mod
    (hh.trans (Nat.mod_eq_of_lt (representation (f:=code u a) (fun i => by unfold code;omega) _).1).symm)
    (legal u a)

/-- Every viable pair occurs in arbitrarily large short-tail full-order
true windows, always followed by an internal 2. -/
theorem real_returns {t u : ℕ} (ht : 3≤t) (hu : t<u) (hr : u≤2*t) (N : ℕ) :
    (∃ h x y s r : ℕ, N≤h ∧ RealFace u h x y ∧ Small t (x^2) s ∧ Small u (x^2) r) ↔
      3*t<2*u ∧ u<2*t ∧ Nat.Coprime t u ∧ Okay t u := by
  rw [← classification ht hu hr]
  constructor
  · rintro ⟨h,x,y,s,r,_,f,hs,hw⟩
    have hv := Grow.short_tail_square f.data.three f.data.nine
    exact ⟨x^2,s,r,hv,f.low,hs,hw⟩
  · rintro ⟨X,s,r,hx,hm,hs,hw⟩
    obtain ⟨h,x,y,h1,f,he⟩ := realize_face hm hx N
    exact ⟨h,x,y,s,r,h1,f,(small_congr (he.of_dvd
      (pow_dvd_pow 3 (by omega : 3*t+1≤3*u+1)))).mpr hs,(small_congr he).mpr hw⟩

/-- The uniform factor 3/2 in the gap cannot be enlarged: the integer
excess at the next possible exponent can be one for every odd t≥7. -/
theorem sharp_gap {t u : ℕ} (ht : 7≤t) (hu : 2*u=3*t+1) (N : ℕ) :
    ∃ h x y s r : ℕ, N≤h ∧ RealFace u h x y ∧ Small t (x^2) s ∧ Small u (x^2) r := by
  apply (real_returns (by omega : 3≤t) (by omega : t<u) (by omega) N).mpr
  have hc : Nat.Coprime t u := by
    have h1 := Nat.gcd_dvd_left t u
    have h2 := Nat.gcd_dvd_right t u
    have h3 := dvd_mul_of_dvd_right h2 2
    rw [hu] at h3
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right h1 3)).mpr h3)
  exact ⟨by omega,by omega,hc,by unfold Okay;omega⟩

end Inverse
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Inverse.Param.small_pair
#print axioms HalfRuns.Inverse.classification
#print axioms HalfRuns.Inverse.criterion
#print axioms HalfRuns.Inverse.real_returns
#print axioms HalfRuns.Inverse.sharp_gap
