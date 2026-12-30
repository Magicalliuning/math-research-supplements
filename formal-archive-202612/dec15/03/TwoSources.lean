import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/- Local lemmas for the two-source obstruction.
   All tables use rational arithmetic. No evaluation by a native oracle. -/
set_option maxHeartbeats 600000
namespace TwoSources

def T3 (x : ℚ) := 4*x^3-3*x
def T5 (x : ℚ) := 16*x^5-20*x^3+5*x
def T6 (x : ℚ) := 32*x^6-48*x^4+18*x^2-1
def s : ℚ := 59/100
def e : ℚ := 1/100000

-- Comparison with a negative number -a/√b, for a,b > 0.
def above (v a b : ℚ) : Bool := decide (v < 0 ∧ v^2*b < a^2)
def below (v a b : ℚ) : Bool := decide (v < 0 ∧ v^2*b > a^2)
theorem chebyshev :
    above (T3 (646/1000)) 1 (1+s^2) = true ∧
    above (T3 (681/1000)) (7-s) (50*(1+s^2)) = true ∧
    above (T3 (681/1000)) 1 (1+(4/5)^2) = true ∧
    above (T5 (8255/10000)) 7 50 = true ∧
    above (T5 (826/1000)) (1+s*4/5) ((1+s^2)*(1+(4/5)^2)) = true ∧
    below (T6 (8183/10000)) 1 (1+s^2) = true ∧
    below (T6 (805/1000)) 1 (1+(4/5)^2) = true := by decide +kernel

theorem caps :
    (861/1000 : ℚ)^2*(1+s^2) < 1 ∧ 1 < (862/1000 : ℚ)^2*(1+s^2) ∧
    (646/1000 : ℚ)^3 + e < (861/1000 : ℚ)/3 ∧
    347/1000 * (826/1000 : ℚ) + e < (861/1000 : ℚ)/3 ∧
    50*(681/1000 : ℚ)^6 < (2711/1000*(826/1000 : ℚ))^2 ∧
    50*(8255/10000 : ℚ)^10 < (2711/1000 : ℚ)^2 ∧
    2711/1000 + 8*2*e < 68/25 ∧
    (1+s^2)*(8183/10000 : ℚ)^12 < (349/1000-2*e)^2 ∧
    (27/64 : ℚ)+e < 422/1000 ∧
    (1+(4/5 : ℚ)^2)*(805/1000 : ℚ)^12 < (430/1000-2*e)^2 ∧
    (1+(4/5 : ℚ)^2)*(862/1000 : ℚ)^2*(826/1000 : ℚ)^10 < (430/1000-2*e)^2 ∧
    (1+(4/5 : ℚ)^2)*(681/1000 : ℚ)^6 < (430/1000-2*e)^2 := by decide +kernel

theorem scalarBounds :
    3*s^2 > 1 ∧ 1+s^2 < (1162/1000 : ℚ)^2 ∧
    125 < (64*(347/1000 : ℚ)-11)^2 ∧
    (1162/1000 : ℚ)*(347/1000) < 404/1000 ∧
    (1+s^2)*(646/1000 : ℚ)^6 < 1/9 ∧
    (256/3125 : ℚ) < (287/1000 : ℚ)^2 ∧
    (2*(22/7 : ℚ)*(82/100))^2 < 27 ∧
    (287/1000 : ℚ) = 35/100*(82/100) := by decide +kernel

theorem slopeSq {w : ℝ} (hw : 0 ≤ w) : w^4*(1-w) ≤ 256/3125 := by
  have h : 0 ≤ (5*w-4)^2*(125*w^3+75*w^2+40*w+16) := by positivity
  linarith

theorem supportToMark {r T Y scale delta sn support : ℝ}
    (hr : 0 < r) (hp : 0 < scale) (hu : scale ≤ 1162/1000)
    (hs : 82/100 * delta ≤ sn) (hi : scale*r*sn = Y-59/100*T)
    (hg : support ≤ 347/1000 + 287/1000*delta)
    (hm : 333/1000 ≤ scale*r*support) :
    333/1000 ≤ 404/1000*r+35/100*(Y-59/100*T) := by
  have pr := mul_pos hp hr
  linarith [mul_le_mul_of_nonneg_right hu hr.le,
    mul_le_mul_of_nonneg_left hs pr.le, mul_le_mul_of_nonneg_left hg pr.le]

-- Estimate a far transverse mark. r is the length of the first point,
-- c,d its cosine and sine, T,Y its unscaled axial and transverse parts.
theorem mark {r c d T Y : ℝ}
    (hr : 0 < r) (hc : r ≤ c) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (ht : T = r*c) (hy : Y = r*d) (hcirc : c^2+d^2 = 1)
    (hs : 59/100*c ≤ d)
    (h : 333/1000 ≤ 404/1000*r+35/100*(Y-59/100*T)) :
    1 ≤ T+159/100*Y ∧ (1+3*(T+59/100*Y))/10 ≤ Y := by
  have cp : 0 < c := lt_of_lt_of_le hr hc
  have hp : 0 < T := by rw [ht]; positivity
  have yp : 0 ≤ Y := by rw [hy]; positivity
  have hlarge : 1/2 < c := by
    by_contra! he
    have a : Y ≤ r := by rw [hy]; nlinarith
    have b : r^2 ≤ T := by rw [ht]; nlinarith
    nlinarith [show r ≤ 1/2 by linarith]
  have e1 : d ≤ 7/4*c := by nlinarith
  have e2 : r ≤ T + 59/100*Y := by
    have : 1 ≤ c + 59/100*d := by
      by_contra! bad
      nlinarith [mul_nonneg hd (show 11800*c-6519*d ≥ 0 by linarith)]
    rw [ht,hy]
    nlinarith
  have e3 : r ≤ Y + 58/100*T := by
    have : 1 ≤ d + 58/100*c := by
      by_contra! bad
      nlinarith [mul_nonneg cp.le (show 11600*d-6636*c ≥ 0 by linarith)]
    rw [ht,hy]
    nlinarith
  have f : 59/100*T ≤ Y := by rw [ht,hy]; nlinarith
  have j : Y ≤ 2*T := by rw [ht,hy]; nlinarith
  constructor <;> linarith

-- The bound is on the reachable support, which can fall short of 1/3.
theorem exposedMark {r c d T Y scale delta sn support : ℝ}
    (hr : 0 < r) (hc : r ≤ c) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (ht : T = r*c) (hy : Y = r*d) (hcirc : c^2+d^2 = 1)
    (hs : 59/100*c ≤ d) (hp : 0 < scale) (hu : scale ≤ 1162/1000)
    (hsn : 82/100 * delta ≤ sn) (hi : scale*r*sn = Y-59/100*T)
    (hg : support ≤ 347/1000 + 287/1000*delta)
    (hm : 1/3 - 2/100000 ≤ scale*r*support) :
    1 ≤ T+159/100*Y ∧ (1+3*(T+59/100*Y))/10 ≤ Y :=
  mark hr hc hd hd1 ht hy hcirc hs
    (supportToMark hr hp hu hsn hi hg (by linarith))

-- Homothety with ratio (m-r)/(m+l) in the asymmetric transverse strip.
theorem contract {m M r l y t : ℝ}
    (hl : 0 < l) (hr : 0 < r) (hm : r < m) (hM : m ≤ M)
    (hy : -l ≤ y) (ht : t * (m+l) = m-r) :
    0 < t ∧ t < 1 ∧ r ≤ (1-t)*M + t*y := by
  have hd : 0 < m+l := by linarith
  have ht0 : 0 < t := by by_contra! h; nlinarith [mul_nonpos_of_nonpos_of_nonneg h hd.le]
  have ht1 : t < 1 := by nlinarith
  exact ⟨ht0, ht1, by
    linarith [mul_le_mul_of_nonneg_left hM (show 0 ≤ 1-t by linarith),
      mul_le_mul_of_nonneg_left hy ht0.le]⟩

def W (z : ℚ) := 6*z^2+8*z^3+3*z^4
-- Upper endpoint B of the earlier reverse matching can be exceeded by 2e.
def saved : ℚ := 9757/1000000
theorem tailBudget :
    (1/2 : ℚ) < 826/1000 ∧ 333/1000 + 2*e < 1/3 ∧
    (1+s^2)*(646/1000 : ℚ)^6 < (333/1000 : ℚ)^2 ∧
    (1+(4/5 : ℚ)^2) < 2^2 ∧
    W (347/1000 + 2*e) - W (347/1000) < saved := by decide +kernel

-- W'(x) = 12*x*(1+x)^2 is increasing for x>=0. This is the corresponding
-- finite difference argument for an overshoot d, with no calculus in Lean.
def Wr (x : ℝ) := 6*x^2+8*x^3+3*x^4
theorem tailBound {B d : ℝ} (hb : 0 ≤ B) (hu : B ≤ 347/1000)
    (hd : 0 ≤ d) (he : d ≤ 2/100000) :
    Wr (B+d) - Wr B < 9757/1000000 := by
  have expansion (x t : ℝ) : Wr (x+t)-Wr x =
      12*x*(1+x)^2*t + (6+24*x+18*x^2)*t^2 + (8+12*x)*t^3 + 3*t^4 := by
    unfold Wr
    ring
  have h : Wr (347/1000+2/100000) - Wr (347/1000) < 9757/1000000 := by
    norm_num [Wr]
  apply lt_of_le_of_lt _ h
  rw [expansion, expansion]
  gcongr

theorem tailCharge {unspent extra bottom top : ℝ}
    (hu : 9757/1000000 ≤ unspent) (he : extra < 9757/1000000)
    (hx : 0 ≤ extra) (hb : 0 < bottom) (ht : top ≤ bottom) :
    extra*top < unspent*bottom :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht hx)
    (mul_lt_mul_of_pos_right (lt_of_lt_of_le he hu) hb)

def cost (a z : ℚ) :=
  let m := min 1 ((1+3*a)/(10*(1-a)))
  let r := (422/1000-z)/((59/100)*(1+z))
  let l := (430/1000-z)/((21/100)*(1+z))
  let v := max 0 (m-r)/(m+l)
  1-v^2

def step (p q : ℚ × ℚ) : Bool :=
  let a := q.1
  let z := q.2
  decide (0 ≤ a ∧ a < p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ z ∧ z < p.2 ∧ p.2 ≤ 349/1000 ∧
    0 < cost a z ∧ cost a z ≤ 1 ∧
    (W p.2-W z)*cost a z < W (-p.1)-W (-a))
def cuts : List (ℚ × ℚ) :=
  [(710/1000,3309/10000), (650/1000,3200/10000), (590/1000,3073/10000),
   (530/1000,2926/10000), (470/1000,2756/10000), (410/1000,2558/10000),(0,0)]
def matchAll : (ℚ × ℚ) → List (ℚ × ℚ) → Bool
  | p, [] => decide (p=(0,0))
  | p, q::more => step p q && matchAll q more
theorem matching : matchAll (1,349/1000) cuts = true := by decide +kernel

-- N,P are the two cumulative moments (multiplied by 12). The hypothesis
-- describes their weighted means, not the conclusion of any numerical test.
def MeanComparison (N P : ℚ → ℝ) : Prop :=
  ∀ a b z u : ℚ, 0 ≤ a → a < b → b ≤ 1 → 0 ≤ z → z < u → u ≤ 349/1000 →
    ∃ m n : ℝ, 0 < m ∧ n ≤ (cost a z : ℝ)*m ∧
      N b - N a = ((W (-b)-W (-a) : ℚ) : ℝ)*m ∧
      P u - P z = ((W u-W z : ℚ) : ℝ)*n

theorem charge {N P : ℚ → ℝ} (h : MeanComparison N P)
    {p q : ℚ × ℚ} (hstep : step p q = true) :
    P p.2 - P q.2 < N p.1 - N q.1 := by
  simp only [step, decide_eq_true_eq] at hstep
  obtain ⟨ha,hab,hb,hz,hzu,hu,_,_,hn⟩ := hstep
  obtain ⟨m,n,hm,hmn,hN,hP⟩ := h _ _ _ _ ha hab hb hz hzu hu
  have hp : 0 ≤ W p.2 - W q.2 := by
    unfold W
    linarith [pow_le_pow_left₀ hz hzu.le 2, pow_le_pow_left₀ hz hzu.le 3,
      pow_le_pow_left₀ hz hzu.le 4]
  have hpos : 0 ≤ ((W p.2-W q.2 : ℚ) : ℝ) := by exact_mod_cast hp
  have hnum : ((W p.2-W q.2 : ℚ) : ℝ) * (cost q.1 q.2 : ℝ) <
      ((W (-p.1)-W (-q.1) : ℚ) : ℝ) := by exact_mod_cast hn
  rw [hP,hN]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hmn hpos)
    (by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hnum hm)

theorem telescope {N P : ℚ → ℝ} (h : MeanComparison N P) (h0 : P 0 = N 0)
    (p : ℚ × ℚ) (xs : List (ℚ × ℚ)) (ht : matchAll p xs = true) :
    P p.2 ≤ N p.1 ∧ (xs ≠ [] → P p.2 < N p.1) := by
  induction xs generalizing p with
  | nil =>
    simp only [matchAll, decide_eq_true_eq] at ht
    subst p
    exact ⟨h0.le, fun hn => False.elim (hn rfl)⟩
  | cons q xs ih =>
    simp only [matchAll, Bool.and_eq_true] at ht
    have h1 := (ih q ht.2).1
    have h2 := charge h ht.1
    have lt : P p.2 < N p.1 := by linarith
    exact ⟨lt.le, fun _ => lt⟩

theorem strictMoment {N P : ℚ → ℝ} (h : MeanComparison N P) (h0 : P 0 = N 0) :
    P (349/1000) < N 1 :=
  (telescope h h0 (1,349/1000) cuts matching).2 (by decide)

#print axioms tailBudget
#print axioms tailBound
#print axioms tailCharge
#print axioms scalarBounds
#print axioms slopeSq
#print axioms supportToMark
#print axioms exposedMark
#print axioms contract
#print axioms charge
#print axioms telescope
#print axioms strictMoment
#print axioms chebyshev
#print axioms caps
#print axioms mark
#print axioms matching
end TwoSources
