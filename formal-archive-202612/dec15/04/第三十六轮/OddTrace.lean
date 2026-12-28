import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
namespace Odd36

theorem pair (t u : ℝ) :
    (t+u)^3+(t-u)^3-((t+u)^2*(t-u)+(t-u)^2*(t+u))=8*t*u^2 := by ring

theorem pair_cost (t u : ℝ) :
    ((t+u)^4+(t-u)^4)/2 =
    ((t^2+u^2-1)^2+4*t^2*u^2)+2*(t^2+u^2)-1 := by ring

theorem even_moment (t u : ℝ) (hs : t+u=150) (hd : 0≤1+4/25*(t-u)) :
    575/8≤t := by linarith

theorem hinge (t d b r : ℝ) (ht : 0≤5+4*t) (hr : r≤49/20)
    (h : 6≤d+r*(5+4*t)) :
    6-49/20*(5+4*t)+4*b ≤ d+4*b := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) ht]

theorem shift_mean (s r c m v : ℝ) (h : s≤36*m)
    (hm : m=v-156*(c-r)^2) : s≤36*v := by nlinarith [sq_nonneg (c-r)]

theorem mean_bound (d E : ℝ) (hE : E≤6001/1000)
    (h : 156*10000*d≤156*505+250*6+12700*E) :
    d<101/1000 := by linarith

theorem dual_gap (E f g A C : ℝ)
    (he : E≤6001/1000) (hf : -19≤f) (hf0 : f≤0)
    (hg : -11≤g) (hg0 : g≤0)
    (hl : 156/1000+f*(E-6)+g*(A-147/5)≤C)
    (hu : C≤0) : 147/5+1/100<A := by
  by_contra! h
  have h1 : f*(E-6)≥ -19/1000 := by
    nlinarith [mul_nonneg (neg_nonneg.mpr hf0) (sub_nonneg.mpr he)]
  have h2 : g*(A-147/5)≥ -11/100 := by
    nlinarith [mul_nonneg (neg_nonneg.mpr hg0) (sub_nonneg.mpr h)]
  linarith

theorem trace_formula (E L : ℝ) :
    1-12*(1/25+4*(144+E)/15625)-(1/25+4*L/3125) =
    4/3125*(147/5-(L+12/5*E)) := by ring

theorem forced_negative (E L : ℝ) (h : 147/5+1/100 < L+12/5*E) :
    1-12*(1/25+4*(144+E)/15625)-(1/25+4*L/3125) < -1/78125 := by
  rw [trace_formula]
  linarith

theorem tube_cost (E P Y e : ℝ)
    (he0 : 0≤e) (he : e≤1/2000000)
    (hP : P=1/25+4*(144+E)/15625)
    (hy : Y≤49/625) (ht : (1-4*e)*P≤Y) (hp : 0≤P) :
    E≤6001/1000 ∧ P<2/25 ∧ 12*(P-Y)≤4*e := by
  have hb := mul_le_mul_of_nonneg_right he hp
  have hu : P<2/25 := by nlinarith
  have hv := mul_le_mul_of_nonneg_left (le_of_lt hu) he0
  refine ⟨?_,hu,?_⟩ <;> nlinarith

theorem bernoulli (e : ℝ) : 1-4*e≤(1-e)^4 := by
  nlinarith [sq_nonneg (e*(e-2)),sq_nonneg e]

theorem even_drift (x y : ℝ) :
    (x+y)^2 ≤ 5/2*x^2+5/3*y^2 := by nlinarith [sq_nonneg (3*x-2*y)]

theorem final (T V e : ℝ) (he : e≤1/2000000)
    (ht : T< -1/78125) (hv : V≤T+24*e) : V<0 := by linarith

#print axioms pair
#print axioms pair_cost
#print axioms even_moment
#print axioms hinge
#print axioms shift_mean
#print axioms mean_bound
#print axioms dual_gap
#print axioms trace_formula
#print axioms forced_negative
#print axioms tube_cost
#print axioms bernoulli
#print axioms even_drift
#print axioms final
end Odd36
