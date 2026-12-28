import CrossOnly
import CrossJump
import CrossSum

namespace HalfRuns
namespace Cross

theorem sign_le {t X s : ℕ} (hs : Small t X s) : s≤1 := by
  rcases hs with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide

/-- The pair forces the second offset branch at both lengths. -/
theorem overlapping {t u X s r : ℕ} (ht : 3≤t) (hu : t<u) (hr : u<2*t) (hx : X%27=9)
    (hm : MirrorDigits (3*u+1) X) (hs : Small t X s) (hw : Small u X r) :
    Law t X s 1 ∧ Law u X r 1 ∧ Nat.Coprime t u ∧ 3*t<2*u ∧ (u*s+t*r)%2=1 := by
  obtain ⟨b,hb,h⟩ := law ht hx (fun i hi => hm i (by omega)) hs
  obtain ⟨c,hc,g⟩ := law (by omega) hx hm hw
  obtain ⟨rfl,rfl,h1,h2⟩ := rigidity h g ht hu hr hb hc hx
  exact ⟨h,g,h1,h2,determinant h g ht hu (by omega)⟩

/-- For fixed t<u<2t, at most one legal (3u+1)-trit prefix supports
small returns in any two directions. The directions are themselves unique. -/
theorem unique {t u X Y s r s' r' : ℕ} (ht : 3≤t) (hu : t<u) (hr : u<2*t)
    (hx : X%27=9) (hy : Y%27=9)
    (hm : MirrorDigits (3*u+1) X) (hn : MirrorDigits (3*u+1) Y)
    (hs : Small t X s) (hw : Small u X r) (hs' : Small t Y s') (hw' : Small u Y r') :
    s=s' ∧ r=r' ∧ X%3^(3*u+1)=Y%3^(3*u+1) := by
  obtain ⟨h,g,hc,_⟩ := overlapping ht hu hr hx hm hs hw
  obtain ⟨h',g',_⟩ := overlapping ht hu hr hy hn hs' hw'
  have he := low_same ht hu hr hc hx hy hm hn h g h' g'
  have ha := sign_eq h h' (sign_le hs) (sign_le hs') (he 0 (by omega)) (he _ (by omega))
  have hb := sign_eq g g' (sign_le hw) (sign_le hw') (he 0 (by omega)) (he _ (by omega))
  subst r'
  exact ⟨ha,rfl,equal_mod (extend_eq g g' (by omega) hm hn (fun i hi => he i (by omega)))⟩

/-- Even when t and u pass the spacing and coprimality tests, a second
different prefix satisfying the two returns gives an internal violation. -/
theorem unique_first {L x y t u Y s r s' r' : ℕ} (h : SFAWindow L x y)
    (ht : 3≤t) (hu : t<u) (hr : u<2*t) (hl : 3*u+1≤L)
    (hx : x^2%27=9) (hy : Y%27=9) (hn : MirrorDigits (3*u+1) Y)
    (hs : Small t (x^2) s) (hw : Small u (x^2) r) (hs' : Small t Y s') (hw' : Small u Y r')
    (hd : s≠s' ∨ r≠r' ∨ x^2%3^(3*u+1)≠Y%3^(3*u+1)) :
    SFAFirst L (x^2) ∧ ¬MirrorDigits (3*u+1) (x^2) := by
  have hb : ¬MirrorDigits (3*u+1) (x^2) := by
    intro hm
    obtain ⟨ha,hb,hc⟩ := unique ht hu hr hx hy hm hn hs hw hs' hw'
    omega
  exact ⟨window_first h (fun hm => hb (fun i hi => hm i (by omega))),hb⟩

end Cross
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Cross.sign_le
#print axioms HalfRuns.Cross.overlapping
#print axioms HalfRuns.Cross.unique
#print axioms HalfRuns.Cross.unique_first
