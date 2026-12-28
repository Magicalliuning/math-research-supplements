import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Fiber04
set_option maxHeartbeats 600000

theorem wider : (49:ℚ)/625 < 157/2000 := by norm_num

theorem window (x : ℝ) (h : x^2+(1-x)^2/12 ≤ 157/2000) :
    193/5000 < x ∧ x < 72/625 := by
  constructor
  · by_contra! he
    nlinarith [sq_nonneg (x-193/5000)]
  · by_contra! he
    nlinarith [sq_nonneg (x-72/625)]

theorem hole (rho v s t L P : ℝ)
    (hp : P ≤ 157/2000)
    (hr : rho^2+(1-rho)^2/12 ≤ P)
    (hv : (2*v)^2+(1-2*v)^2/12 ≤ P)
    (hpair : v=s*t)
    (hm : (s+t)^2/2+(1-s-t)^2/8 ≤ rho)
    (hcentre : 1/5 ≤ rho+2*v+L)
    (hgram : 1/13+4*v*L ≤ P) : False := by
  have h1 := (window rho (hr.trans hp)).2
  have h2 := (window (2*v) (hv.trans hp)).1
  have h3 : s+t < 89/250 := by
    by_contra! he
    nlinarith [sq_nonneg (s+t-89/250)]
  have h4 : 0 < s+t := by
    by_contra! he
    nlinarith [sq_nonneg (s+t)]
  have h5 : 4*v < (89/250:ℝ)^2 := by
    nlinarith [sq_nonneg (s-t)]
  have h6 : 214/10000 < L := by linarith
  nlinarith [mul_pos (show 0 < 2*v-193/5000 by linarith)
    (show 0 < L-214/10000 by linarith)]

theorem support (rho : ℝ) (h1 : rho^2+(1-rho)^2/12 ≤ 157/2000)
    (h2 : 1 ≤ 8*rho) : False := by
  linarith [(window rho h1).2]

theorem four_rows (a b c d : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : 1 ≤ c) (hd : 1 ≤ d) (hs : 9 ≤ a+b+c+d)
    (hab : a+b ≤ 5) (hcd : c+d ≤ 5)
    (h1 : a+b+b+c ≤ 7) (h2 : b+c+c+d ≤ 7) :
    b=1 ∧ c=1 ∧ 3≤a ∧ a≤4 ∧ 3≤d ∧ d≤4 := by omega

theorem chain (a b c d : ℝ) (h1 : b-a=c-b) (h2 : c-b=d-c)
    (h3 : c-a=a-d) : a=b ∧ b=c ∧ c=d := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem five_rows (a b c d e : ℝ) (h1 : b-a=c-b) (h2 : c-b=d-c)
    (h3 : d-c=e-d) (h4 : e-d=a-e) :
    a=b ∧ b=c ∧ c=d ∧ d=e := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem pairs (n : ℕ) (h1 : 10 ≤ n) (h2 : n ≤ 12) :
    6*((n-8)*(n-9)+8) < n*(n-1) := by
  have h : n=10 ∨ n=11 ∨ n=12 := by omega
  rcases h with rfl|rfl|rfl <;> decide

theorem singles (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (ha2 : a = 2 → b=5) (hb2 : b=2 → a=5) : 6 ≤ a+b := by omega

theorem sizes (n : ℕ) (hn : n=4 ∨ n=5) :
    (if n=4 then 20 else 70)*2^(n-1) ≤ 1120 := by
  rcases hn with rfl | rfl <;> decide

theorem flat_axis (n : ℝ) (hn : 25 ≤ n) :
    (1+4/(n+1))/5 < 1/4 := by
  have he : (4:ℝ)/(n+1)<1/4 := (div_lt_iff₀ (by linarith : 0<n+1)).mpr (by linarith)
  linarith

end Fiber04
#print axioms Fiber04.wider
#print axioms Fiber04.window
#print axioms Fiber04.hole
#print axioms Fiber04.support
#print axioms Fiber04.four_rows
#print axioms Fiber04.chain
#print axioms Fiber04.five_rows
#print axioms Fiber04.pairs
#print axioms Fiber04.singles
#print axioms Fiber04.sizes
#print axioms Fiber04.flat_axis
