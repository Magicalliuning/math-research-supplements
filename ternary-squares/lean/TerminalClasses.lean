import TerminalSeventy
import CyclicLift

namespace HalfRuns
namespace Terminal
open Cross Cyclic

def Allowed (u : ℕ) : Prop :=
  u%78=3 ∨ u%78=21 ∨ u%78=27 ∨ u%78=45 ∨ u%78=69 ∨ u%78=75

theorem reduce_78 {u : ℕ} (hp : u%6=3) (hd : ¬39 ∣ u)
    (h : 0≤jacobiSym 79 ((10+3*3^u)%316)) : Allowed u := by
  have hm := exponent_mod (t:=u) (d:=78) (m:=316) (by decide)
  have he : (10+3*3^u)%316=(10+3*3^(u%78))%316 := (hm.mul_left 3).add_left 10
  rw [he] at h
  by_contra hn
  unfold Allowed at hn
  have h1 : u%78=9 ∨ u%78=15 ∨ u%78=33 ∨ u%78=51 ∨ u%78=57 ∨ u%78=63 := by omega
  rcases h1 with h1|h1|h1|h1|h1|h1 <;> rw [h1] at h
  · rw [show (10+3*3^9)%316=283 by decide] at h
    norm_num at h
  · rw [show (10+3*3^15)%316=263 by decide] at h
    norm_num at h
  · rw [show (10+3*3^33)%316=23 by decide] at h
    norm_num at h
  · rw [show (10+3*3^51)%316=223 by decide] at h
    norm_num at h
  · rw [show (10+3*3^57)%316=131 by decide] at h
    norm_num at h
  · rw [show (10+3*3^63)%316=55 by decide] at h
    norm_num at h

theorem six_classes {t u x y s r : ℕ} (hw : SFAWindow (3*u+1) x y) (ht : 3≤t)
    (hu : t<u) (hr : u<2*t) (hx : x^2%27=9) (hm : MirrorDigits (3*u+1) (x^2))
    (hs : Small t (x^2) s) (hg : Small u (x^2) r) :
    Allowed u ∧ 13 ∣ y ∧ (3*t+3≤2*u) ∧ s=1 ∧ r=0 := by
  obtain ⟨h0,h1,h2,hc,_⟩ := double hw ht hu hr hx hm hs hg
  obtain ⟨hh,_,hy,_⟩ := end13 hw ht hu hr hx hm hs hg
  have hd := no_39 (pair hw ht hu hr hx hm hs hg) hc
  obtain ⟨_,b,f⟩ := end_shape hw (by omega) hx hm hg
  have hb : b=1 := by
    obtain ⟨A,B,C,ha,hb,_,_,hj⟩ := f.shape
    have g := (overlapping ht hu hr hx hm hs hg).2.1
    have hz := Inverse.fixed (by omega : 3≤u) hx hm (sign_le hg) g
    dsimp only at hz
    omega
  subst b
  exact ⟨reduce_78 h0 hd (f.fixed hw (by omega) (by omega)),hy,hh,h1,h2⟩

theorem classes_first {t u x y s r : ℕ} (hw : SFAWindow (3*u+1) x y) (ht : 3≤t)
    (hu : t<u) (hr : u<2*t) (hx : 3 ∣ x) (hn : ¬9 ∣ x)
    (hs : Small t (x^2) s) (hg : Small u (x^2) r)
    (hf : ¬Allowed u ∨ ¬13 ∣ y ∨ 2*u<3*t+3 ∨ s≠1 ∨ r≠0) :
    SFAFirst (3*u+1) (x^2) := by
  apply window_first hw
  intro hm
  have h := six_classes hw ht hu hr (Grow.short_tail_square hx hn) hm hs hg
  rcases hf with h0|h0|h0|h0|h0
  · exact h0 h.1
  · exact h0 h.2.1
  · omega
  · omega
  · omega

end Terminal
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Terminal.reduce_78
#print axioms HalfRuns.Terminal.six_classes
#print axioms HalfRuns.Terminal.classes_first
