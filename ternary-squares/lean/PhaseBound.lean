import PhasePower
import PhaseTable

namespace HalfRuns
namespace Phase
open Terminal Cross

theorem bound {t u x y s r : ℕ} (hw : SFAWindow (3*u+1) x y) (ht : 3≤t)
    (hh : t<u) (hr : u<2*t) (hx : x^2%27=9) (hm : MirrorDigits (3*u+1) (x^2))
    (hs : Small t (x^2) s) (hg : Small u (x^2) r) :
    ∀ q a b c : ℕ, Off q → Off a → Off b → Off c → ¬q*a*b*c ∣ u := by
  have h : Admits base 1 u := by
    intro d e he h3
    rw [one_mul]
    exact to_base (divisor hw ht hh hr hx hm hs hg d e he h3)
  intro q a b c
  exact no_product h

theorem factor_first {t u x y s r q a b c : ℕ} (hw : SFAWindow (3*u+1) x y)
    (ht : 3≤t) (hh : t<u) (hr : u<2*t) (hx : 3 ∣ x) (hn : ¬9 ∣ x)
    (hs : Small t (x^2) s) (hg : Small u (x^2) r)
    (hq : Off q) (ha : Off a) (hb : Off b) (hc : Off c) (hd : q*a*b*c ∣ u) :
    SFAFirst (3*u+1) (x^2) := by
  apply window_first hw
  intro hm
  exact bound hw ht hh hr (Grow.short_tail_square hx hn) hm hs hg q a b c hq ha hb hc hd

end Phase
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Phase.bound
#print axioms HalfRuns.Phase.factor_first
