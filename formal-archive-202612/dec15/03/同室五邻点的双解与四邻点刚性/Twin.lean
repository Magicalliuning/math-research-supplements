import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace Twin
noncomputable section
abbrev P := ℝ × ℝ
def X (t : ℝ) : P := (-4*t,15*t)
def F : P := (1/12,-1/6)
def S (u v : ℝ) : P := (u,-v)
def A : P := (1,0)
def B : P := (0,1)
def area (p q r : P) : ℝ :=
  (q.1-p.1)*(r.2-p.2) - (q.2-p.2)*(r.1-p.1)
def d (t : ℝ) := area (X t) A B
def f (t : ℝ) := area (X t) F A
def U (r : ℝ) := 40/9+(64/9-1/1000000)/r
def W (r : ℝ) := 62/9+(110/9-15/4000000)/r
def poly (r : ℝ) := r^2-62*r/9-223/18+173/48000000

theorem parameter : ∃ r : ℝ, 8 < r ∧ r < 9 ∧ poly r = 0 := by
  let c : ℝ := (31/9)^2 + 223/18 - 173/48000000
  have h : 0 < c := by unfold c; norm_num
  have hs := Real.sq_sqrt h.le
  have hp := Real.sqrt_nonneg c
  refine ⟨31/9 + Real.sqrt c, ?_, ?_, ?_⟩
  · by_contra! he
    have := mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ (8:ℝ)-31/9+Real.sqrt c from add_nonneg (by norm_num) hp)
    unfold c at *
    nlinarith
  · by_contra! he
    have := mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ (9:ℝ)-31/9+Real.sqrt c from add_nonneg (by norm_num) hp)
    unfold c at *
    nlinarith
  · unfold poly
    unfold c at *
    nlinarith

theorem data (r : ℝ) (h : 8 < r) (k : r < 9) (p : poly r = 0) :
    26/5 < U r ∧ U r < 27/5 ∧ 41/5 < W r ∧ W r < 17/2 ∧
    area F (S (U r) (W r)) A = r := by
  have hr : 0 < r := by linarith
  unfold poly at p
  unfold area F S U W A
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> linarith

theorem orientations (u v t : ℝ)
    (h : 26/5 < u) (k : u < 27/5) (l : 41/5 < v) (m : v < 17/2)
    (p : -(1/1000) ≤ t) (q : t ≤ 1/1000) :
    0 < area (X t) F (S u v) ∧ 0 < f t ∧ 0 < area (X t) F B ∧
    0 < area (X t) (S u v) A ∧ 0 < area (X t) (S u v) B ∧ 0 < d t ∧
    0 < area F (S u v) A ∧ 0 < area F (S u v) B ∧ 0 < area F A B ∧
    0 < area (S u v) A B ∧ 0 < area (X t) F B - f t/3 := by
  have hu : 0 < u := by linarith
  have hv : 0 < v := by linarith
  have u1 := mul_le_mul_of_nonneg_left p hu.le
  have u2 := mul_le_mul_of_nonneg_left q hu.le
  have v1 := mul_le_mul_of_nonneg_left p hv.le
  have v2 := mul_le_mul_of_nonneg_left q hv.le
  unfold d f area X F S A B
  dsimp
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

def mass (r t : ℝ) := (4/3)*d t + f t + r
def first (r t : ℝ) := d t * ((4/3)*(-4*t)+7/3) +
    f t * (-4*t+1/12+2) + r*(U r+1/12+2)
def second (r t : ℝ) := d t * ((4/3)*(15*t)+5/3) +
    f t * (15*t-1/6) + r*(-W r-1/6)

theorem expansion (r t : ℝ) (h : 0 < r) :
    mass r t = r + 3/2 - t/4 ∧
    first r t - (235/36)*mass r t = t^2-1/1000000 ∧
    second r t + (127/18)*mass r t = -(15/4)*(t^2-1/1000000) := by
  unfold first second mass d f area X A F B U W
  dsimp
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

theorem same (r t : ℝ) (h : 8 < r) (p : t^2 = 1/1000000) :
    0 < mass r t ∧ first r t / (4*mass r t) = 235/144 ∧
      second r t / (4*mass r t) = -(127/72) := by
  obtain ⟨e,f1,f2⟩ := expansion r t (by linarith)
  have ht : t ≤ 1 := by nlinarith [sq_nonneg (t-1)]
  have hm : 0 < mass r t := by linarith
  have hd : 0 < 4*mass r t := by linarith
  refine ⟨hm,?_,?_⟩ <;> rw [div_eq_iff hd.ne'] <;> linarith

theorem distinct (r : ℝ) (h : 8 < r) :
    mass r (-(1/1000)) - mass r (1/1000) = 1/2000 := by
  linarith [(expansion r (-(1/1000)) (by linarith)).1,
    (expansion r (1/1000) (by linarith)).1]

theorem four (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x+y = 2 ∧ (a+c)*x = (b+d)*y := by
  have h : 0 < a+b+c+d := by linarith
  refine ⟨2*(b+d)/(a+b+c+d),2*(a+c)/(a+b+c+d),
    div_pos (by linarith) h,div_pos (by linarith) h,?_,?_⟩ <;> field_simp
  ring

theorem strict (a b c d : ℝ) (ha : 0 < a) (hab : a+b = 2)
    (hc : a ≤ c) (hd : a ≤ d) : 2 < b + c + d := by linarith

#print axioms parameter
#print axioms data
#print axioms orientations
#print axioms expansion
#print axioms same
#print axioms distinct
#print axioms four
#print axioms strict
end
end Twin
