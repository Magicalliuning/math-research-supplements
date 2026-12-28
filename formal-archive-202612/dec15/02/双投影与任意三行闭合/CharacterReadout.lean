import Mathlib

namespace CharacterReadout

def rho : Fin 4 → ℤ := ![1,1,-1,1]
def w : Fin 4 → Fin 4 → ℤ := ![![1,1,1,1],![1,1,-1,-1],![1,-1,1,-1],![1,-1,-1,1]]
def h (z i : Fin 4) := rho i * w i z

theorem walsh : ∀ i z : Fin 4, ∑ j : Fin 4, w i j * h z j = 2*rho z*h z i := by
  decide

theorem basis : ∀ z k : Fin 4, ∑ j : Fin 4, h z j * h k j = if z=k then 4 else 0 := by
  decide

theorem selected : ∀ i j : Fin 4, h 0 i * h 0 j + h 3 i * h 3 j =
    (if i=j then (2:ℤ) else 0) + if i.val + j.val = 3 then 2 * w i 3 else 0 := by
  decide

theorem mixture (a b c d y : ℝ) (ha : a = 3*y/6) (hb : b = 3*y/6)
    (hc : c = 3*y/6) (hd : d = 3*y/6) :
    a+b=y ∧ a+c=y ∧ a+d=y ∧ b+c=y ∧ b+d=y ∧ c+d=y := by
  rw [ha,hb,hc,hd]
  repeat' apply And.intro
  all_goals ring

theorem bad_split (s d t : ℝ) (hs : 5197/1000 ≤ s) (hd : d ≤ 191/100)
    (ht : 384/1000 ≤ t) : (17/10:ℝ) < (s-2*d/(2+t^2))/2 := by
  have hb : (214/100:ℝ) ≤ 2+t^2 := by nlinarith
  have hp : 0 < 2+t^2 := by linarith
  have h1 : 2*d/(2+t^2) < 179/100 := by
    apply (div_lt_iff₀ hp).mpr
    linarith
  linarith

theorem split_norm (x t d s : ℝ) (h1 : s = 1+t+2*d) (h2 : s*t=2) :
    (2+4*t+4*d)*x=s*((2+t^2)*x) := by
  linear_combination -2*x*h1 - t*x*h2

#print axioms walsh
#print axioms basis
#print axioms selected
#print axioms mixture
#print axioms bad_split
#print axioms split_norm
end CharacterReadout
