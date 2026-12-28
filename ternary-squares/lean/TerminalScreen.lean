import TerminalFactors
import PhaseBound

namespace HalfRuns
namespace Terminal
open Cross Phase

def Sparse (u : ℕ) : Prop := ∀ q a b c : ℕ,
  Off q → Off a → Off b → Off c → ¬q*a*b*c ∣ u

/-- The short terminal screen uses only u. -/
def Possible (u : ℕ) : Prop :=
  (u%6=3 ∨ u%6=5) ∧
    (Split (3^u) (3^((u+1)/2)) ∨
      (u%6=3 ∧ (13 ∣ u ∨ (Allowed u ∧ Sparse u))))

theorem Record.sparse {u x y : ℕ} (hw : SFAWindow (3*u+1) x y)
    (hu : u%6=3) (hn : ¬13 ∣ u) (f : Record u (x^2) 1) :
    Allowed u ∧ Sparse u := by
  have h0 := reduce_78 hu (by omega) (f.fixed hw (by omega) (by omega))
  refine ⟨h0,?_⟩
  rcases f.residue with ⟨h,_⟩|⟨_,h⟩
  · omega
  have h1 := (ysq hw).trans (h.add_right 1)
  rw [show 9+3*3^u+1=10+3*3^u by omega] at h1
  have ha : Admits base 1 u := by
    intro d e he h3
    rw [one_mul]
    exact to_base (inherited hu hn h1 he h3)
  intro q a b c
  exact no_product ha

theorem screen {u x y s : ℕ} (hw : SFAWindow (3*u+1) x y)
    (hu : 3≤u) (hx : x^2%27=9) (hm : MirrorDigits (3*u+1) (x^2))
    (hg : Small u (x^2) s) : s=0 ∧ Possible u := by
  obtain ⟨h0,h⟩ := forced hw hu hx hm hg
  refine ⟨h0,by omega,?_⟩
  rcases h with h|⟨h,f⟩
  · obtain ⟨_,b,f⟩ := end_shape hw hu hx hm hg
    have h1 := f.small
    rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
    · exact Or.inl (f.split hw hu (by omega))
    right
    refine ⟨h,?_⟩
    by_cases hd : 13 ∣ u
    · exact Or.inl hd
    · exact Or.inr (f.sparse hw h hd)
  · exact Or.inl (f.split hw hu (by omega))

theorem screen_first {u x y s : ℕ} (hw : SFAWindow (3*u+1) x y)
    (hu : 3≤u) (hx : 3 ∣ x) (hn : ¬9 ∣ x) (hg : Small u (x^2) s)
    (hf : s≠0 ∨ ¬Possible u) : SFAFirst (3*u+1) (x^2) := by
  apply window_first hw
  intro hm
  have h := screen hw hu (Grow.short_tail_square hx hn) hm hg
  exact hf.elim (fun h0 => h0 h.1) (fun h0 => h0 h.2)

end Terminal
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Terminal.Record.sparse
#print axioms HalfRuns.Terminal.screen
#print axioms HalfRuns.Terminal.screen_first
