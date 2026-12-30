import Edge
namespace Lens
open Mesh Real Remainder
noncomputable section
variable {h R j k : ℕ} {x y : ℝ}

theorem topBound (p : 0<h) (j : ℕ) : theta h (top h j) ≤ (j:ℝ)*(π/2) := by
  have z : (top h j:ℝ) ≤ (j:ℝ)*h := by exact_mod_cast (min_le_right (4*h) (j*h))
  unfold theta
  rw [← halfTurn p,← mul_assoc]
  exact mul_le_mul_of_nonneg_right z (stepPos p).le

theorem angleNonneg (p : 0<h) (s : Place h R j) : 0 ≤ angle s :=
  mul_nonneg s.nn (stepPos p).le

theorem angleTop (p : 0<h) (s : Place h R j) : angle s ≤ theta h (top h j) := by
  apply mul_le_mul_of_nonneg_right _ (stepPos p).le
  exact s.hi.elim (fun t => t.le) (fun t => t.2.le.trans (Nat.cast_nonneg _))

theorem argHalf (u : 0 ≤ x) (v : x ≤ (j:ℝ)*(π/2)) : x/(j:ℝ) ∈ Set.Icc 0 (π/2) := by
  by_cases q : j=0
  · simp [q]; positivity
  exact ⟨by positivity,(div_le_iff₀ (by positivity : (0:ℝ)<j)).mpr (by linarith only [v])⟩

theorem ampMonotone (u : 0 ≤ x) (l : x ≤ y) (v : y ≤ (j:ℝ)*(π/2)) :
    0 ≤ A j y ∧ A j y ≤ A j x := by
  have e := argHalf (u.trans l) v
  have p := Real.cos_nonneg_of_mem_Icc (x:=y/j) ⟨by linarith [e.1,Real.pi_pos],e.2⟩
  exact ⟨pow_nonneg p _,pow_le_pow_left₀ p (cos_le_cos_of_nonneg_of_le_pi
    (by positivity) (by linarith [e.2,pi_pos]) (div_le_div_of_nonneg_right l (by positivity))) _⟩

def length (s : Place h R j) := A j (angle s)*s.c.val

theorem lengthNonneg (p : 0<h) (s : Place h R j) : 0 ≤ length s :=
  mul_nonneg (ampMonotone (angleNonneg p s) le_rfl
    ((angleTop p s).trans (topBound p j))).1 s.c.nn

theorem angleDist (p : 0<h) (s : Place h R j) (i : Bool) :
    |angle s - theta h (s.ang i)| ≤ step h := by
  have z := s.near i
  rw [abs_le]
  unfold angle theta
  constructor
  · linarith only [mul_le_mul_of_nonneg_right z.1 (stepPos p).le]
  · linarith only [mul_le_mul_of_nonneg_right z.2.le (stepPos p).le]

theorem sandwich (p : 0<h) (s : Place h R j) (i : Bool) :
    A j (theta h (min (s.ang i+1) (top h j))) ≤ A j (angle s) ∧
    A j (angle s) ≤ A j (theta h (s.ang i-1)) := by
  have hstep := (stepPos p).le
  have w := s.near i
  constructor
  · apply (ampMonotone (angleNonneg p s) _ _).2
    · unfold theta
      rw [Nat.cast_min,min_mul_of_nonneg _ _ hstep]
      apply le_min _ (angleTop p s)
      rw [Nat.cast_add,Nat.cast_one]
      exact mul_le_mul_of_nonneg_right w.2.le hstep
    · apply le_trans _ (topBound p j)
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) hstep
  · apply (ampMonotone (by unfold theta; positivity) _ ((angleTop p s).trans (topBound p j))).2
    apply mul_le_mul_of_nonneg_right _ hstep
    by_cases z : 1 ≤ s.ang i
    · rw [Nat.cast_sub z,Nat.cast_one]
      exact w.1
    · rw [show s.ang i - 1 = 0 by omega,Nat.cast_zero]
      exact s.nn

theorem radLE {i l : ℕ} (hr : 0 < R) (u : i ≤ l) (v : l ≤ R) :
    rad R i ≤ rad R l := by
  apply div_le_div_of_nonneg_right _ (spos hr).le
  apply Int.cast_le.mpr
  unfold node
  exact sub_le_sub_left (pow_le_pow_left₀ (by omega) (by omega) _) _

theorem around (c : Cell R) (i : Bool) :
    rad R (c.ix i-1) ≤ c.val ∧ c.val ≤ rad R (min (c.ix i+1) R) := by
  have r := Nat.zero_lt_of_lt c.lt
  constructor
  · rw [← fixed c.w (rad R (c.ix i-1))]
    apply mono c.inside
    intro b
    apply radLE r _ (c.ok b)
    cases i <;> cases b <;> simp [Cell.ix]
    omega
  · apply common c.inside
    intro b
    apply radLE r _ (min_le_right _ _)
    apply le_min _ (c.ok b)
    cases i <;> cases b <;> simp [Cell.ix]
    omega
end

def hull (a b : B) : B := ⟨a.l,b.h⟩
def pad (a : B) : B := ⟨-a.h,a.h⟩
def rNode (R i : ℕ) := div (num (node R i)) (R*R)
def disk (h R j a i : ℕ) : B :=
  mul (hull (radius h j (min (a+1) (top h j))).v (radius h j (a-1)).v)
    (hull (rNode R (i-1)) (rNode R (min (i+1) R)))
def low (a : B) := (a.l*G)/D
def high (a : B) := ceilZ (a.h*G) D
def span (h R j a i : ℕ) : Span :=
  let r := disk h R j a i
  ⟨max 0 (low r),high r,low (mul r (plus (sn h a) (pad (stride h))))⟩
def gap (h a b : ℕ) : Gap :=
  let t := (a+b)%(4*h)
  let d := pad (plus (stride h) (stride h))
  ⟨high (plus (neg (sn h t)) d),low (plus (cs h t) d)⟩

noncomputable section
variable {h R j k : ℕ} {x y z : ℝ} {a b : B}
theorem Has.hull (u : Has a x) (v : Has b y) (w : x ≤ z ∧ z ≤ y) : Has (Lens.hull a b) z :=
  ⟨u.1.trans (mul_le_mul_of_nonneg_left w.1 dp.le),
    (mul_le_mul_of_nonneg_left w.2 dp.le).trans v.2⟩

theorem Has.widen (u : Has a x) (v : Has b y) (w : |z-x| ≤ y) :
    Has (plus a (pad b)) z := by
  have e := abs_le.mp w
  have f : Has (pad b) (z-x) := by
    simp only [Has,pad,Int.cast_neg]
    constructor <;> linarith only [mul_le_mul_of_nonneg_left e.1 dp.le,
      mul_le_mul_of_nonneg_left e.2 dp.le,v.2]
  simpa only [add_comm x (z-x),sub_add_cancel] using u.add f

theorem rNodeH (hr : 0 < R) (i : ℕ) : Has (rNode R i) (rad R i) := by
  have s := (lit (node R i)).div (show 0<R*R by positivity)
  simpa [rNode,rad,sqR] using s

theorem diskH (p : 0<h) (s : Place h R j) (a i : Bool) :
    Has (disk h R j (s.ang a) (s.c.ix i)) (length s) := by
  have r := Nat.zero_lt_of_lt s.c.lt
  have u := small s a
  have z : min (s.ang a+1) (top h j) ≤ 4*h := (min_le_right _ _).trans (min_le_left _ _)
  have k := (ampH (y:=0) p z j).v.hull
    (ampH (y:=0) p (show s.ang a-1 ≤ 4*h by omega) j).v (sandwich p s a)
  exact k.mul ((rNodeH r _).hull (rNodeH r _) (around s.c i))

theorem gp : (0:ℝ) < G := by norm_num [Mesh.G]
theorem Has.round (u : Has a x) : (low a:ℝ) ≤ (G:ℝ)*x ∧ (G:ℝ)*x ≤ high a := by
  have l := floorR (a.l*G) (show 0<D by decide)
  have v := ceilR (a.h*G) (show 0<D by decide)
  push_cast at l v
  unfold low high
  constructor <;> apply le_of_mul_le_mul_right _ dp <;>
    linarith only [l,v,mul_le_mul_of_nonneg_left u.1 gp.le,mul_le_mul_of_nonneg_left u.2 gp.le]

theorem spanH (p : 0<h) (s : Place h R j) (a i : Bool) :
    (span h R j (s.ang a) (s.c.ix i)).fits (G*length s) (G*(length s*sin (angle s))) := by
  have u := diskH p s a i
  have v := (snH p (small s a)).widen (strideH p)
    ((Real.abs_sin_sub_sin_le _ _).trans (angleDist p s a))
  refine ⟨?_,u.round.2,(u.mul v).round.1⟩
  simp only [span,Int.cast_max,Int.cast_zero]
  exact max_le (mul_nonneg gp.le (lengthNonneg p s)) u.round.1

theorem gapHolds (p : 0<h) (s : Place h R j) (t : Place h R k) (a b : Bool) :
    let e := gap h (s.ang a) (t.ang b)
    (e.co:ℝ) ≤ G*cos (angle s+angle t) ∧ (G:ℝ)*(-sin (angle s+angle t)) ≤ e.sn := by
  have d : |(angle s+angle t)-(theta h (s.ang a)+theta h (t.ang b))| ≤ step h+step h := by
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (angleDist p s a) (angleDist p t b))
  have e := wrapH p (s.ang a) (t.ang b)
  have bnd := (strideH p).add (strideH p)
  have c := e.2.widen bnd ((abs_cos_sub_cos_le _ _).trans d)
  have z := e.1.neg.widen (z:=-sin (angle s+angle t)) bnd (by
    rw [neg_sub_neg,abs_sub_comm]
    exact (abs_sin_sub_sin_le _ _).trans d)
  exact ⟨c.round.1,z.round.2⟩
end

end Lens
