import TerminalShape
import TerminalThree
import TerminalQR
import CrossResult
import InverseBlocks

namespace HalfRuns
namespace Terminal
open Cross Sharp

theorem forced {t x y s : ℕ} (hw : SFAWindow (3*t+1) x y)
    (ht : 3≤t) (hx : x^2%27=9) (hm : MirrorDigits (3*t+1) (x^2))
    (hs : Small t (x^2) s) :
    s=0 ∧ (t%6=3 ∨ (t%6=5 ∧ Record t (x^2) 0)) := by
  obtain ⟨h0,b,f⟩ := end_shape hw ht hx hm hs
  have hp := phase hw f
  refine ⟨h0,?_⟩
  have hn : ¬2 ∣ t := by
    intro hd
    have hl := modulus (nine_mod (by omega) hd)
    rcases f.residue with ⟨_,h⟩|⟨hb,h⟩
    · exact odd_power h (by unfold phi;omega)
    · exact tag_one (by omega : 0<t) (by omega) h
  by_cases hv : t%6=3
  · exact Or.inl hv
  have hb : b=0 := by omega
  subst b
  exact Or.inr ⟨by omega,f⟩

theorem obstruction {t x y s : ℕ} (hw : SFAWindow (3*t+1) x y)
    (ht : 3≤t) (hx : 3 ∣ x) (hn : ¬9 ∣ x) (hs : Small t (x^2) s)
    (hv : s=1 ∨ (t%6≠3 ∧ t%6≠5)) : SFAFirst (3*t+1) (x^2) := by
  apply window_first hw
  intro hm
  have h := forced hw ht (Grow.short_tail_square hx hn) hm hs
  omega

theorem double {t u x y s r : ℕ} (hw : SFAWindow (3*u+1) x y) (ht : 3≤t)
    (hu : t<u) (hr : u<2*t) (hx : x^2%27=9) (hm : MirrorDigits (3*u+1) (x^2))
    (hs : Small t (x^2) s) (hg : Small u (x^2) r) :
    u%6=3 ∧ s=1 ∧ r=0 ∧ Nat.Coprime t u ∧ 3*t<2*u := by
  obtain ⟨h0,hv⟩ := forced hw (by omega) hx hm hg
  obtain ⟨_,h,hc,he,h1⟩ := overlapping ht hu hr hx hm hs hg
  have ht' := sign_le hs
  have h2 : s=1 := by
    by_contra hn
    rw [h0,show s=0 by omega] at h1
    simp at h1
  refine ⟨?_,h2,h0,hc,he⟩
  rcases hv with hv|⟨_,f⟩
  · exact hv
  obtain ⟨A,B,C,ha,hb,_,_,hj⟩ := f.shape
  have h3 := Inverse.fixed (by omega : 3≤u) hx hm (sign_le hg) h
  dsimp only at h3
  omega

theorem double_first {t u x y s r : ℕ} (hw : SFAWindow (3*u+1) x y) (ht : 3≤t)
    (hu : t<u) (hr : u<2*t) (hx : 3 ∣ x) (hn : ¬9 ∣ x)
    (hs : Small t (x^2) s) (hg : Small u (x^2) r) (hf : u%6≠3 ∨ s=0 ∨ r=1) :
    SFAFirst (3*u+1) (x^2) := by
  apply window_first hw
  intro hm
  have h := double hw ht hu hr (Grow.short_tail_square hx hn) hm hs hg
  omega

end Terminal
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Terminal.forced
#print axioms HalfRuns.Terminal.obstruction
#print axioms HalfRuns.Terminal.double
#print axioms HalfRuns.Terminal.double_first
