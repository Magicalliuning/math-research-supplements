import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
namespace Section
set_option maxHeartbeats 1600000

-- Half-section estimate. H is the full integral, A the smaller one.
theorem cap {p r s H A c : ℝ} (hp : 0 < p) (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ p)
    (ha : A ≤ c*(p*s-s^2/2)+c*(p-s)*(r-s)/2)
    (hd : H-A ≥ c*(p-s)*(p-r)/2) :
    p^2*A ≤ (p^2-(p-s)*(p-r))*H := by
  have h : 0 ≤ p^2-(p-s)*(p-r) := by
    nlinarith [mul_nonneg hs (sub_nonneg.mpr hr),mul_nonneg hp.le (hs.trans hsr)]
  have g := mul_nonneg (sub_nonneg.mpr (hsr.trans hr)) (sub_nonneg.mpr hr)
  linarith only [mul_le_mul_of_nonneg_left ha g,mul_le_mul_of_nonneg_left hd h]

-- y^2 - u*y + a ≤ 0, positive y and preceding radius u.
theorem fwd {u y a U Y : ℝ} (hy : 0 ≤ y)
    (h : y^2-u*y+a ≤ 0) (hu : u ≤ U)
    (hs : U ≤ 2*Y) (he : 0 ≤ Y^2-U*Y+a) : y ≤ Y := by
  by_contra! hn
  have hh := mul_pos (sub_pos.mpr hn) (show 0 < y+Y-U by linarith)
  nlinarith only [h, hh, he, mul_le_mul_of_nonneg_right hu hy]

theorem back {u y a L W : ℝ} (_hy : 0 ≤ y)
    (h : y^2-u*y+a ≤ 0) (hw : 0 < W) (hl : W ≤ y)
    (hs : L ≤ 2*W) (he : 0 ≤ W^2-L*W+a) : L ≤ u := by
  by_contra! hn
  have ht := mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ y+W-L by linarith)
  nlinarith only [h,ht,he,mul_lt_mul_of_pos_right hn (hw.trans_le hl)]

theorem radii {a b c d e f : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (p : a^2-0*a-0.64*0.36 ≤ 0)
    (q : b^2-a*b-0.34*0.30 ≤ 0)
    (r : c^2-b*c-0.055*0.285 ≤ 0)
    (s : d^2-c*d+0.19*0.245 ≤ 0)
    (t : e^2-d*e+0.372*0.182 ≤ 0)
    (u : f^2-e*f+0.465*0.093 ≤ 0) :
    0.4743 ≤ a ∧ 0.635 ≤ b ∧ 0.6588 ≤ c ∧ c ≤ 0.6633 ∧
    d ≤ 0.5836 ∧ e ≤ 0.424 ∧ f ≤ 0.254 := by
  have a1 : a ≤ 0.48 := by nlinarith only [p]
  have b1 : b ≤ 0.6396 := fwd hb (a := -(0.34*0.30)) (by linarith only [q]) a1
    (by norm_num) (by norm_num)
  have c1 : c ≤ 0.6633 := fwd hc (a := -(0.055*0.285)) (by linarith only [r]) b1
    (by norm_num) (by norm_num)
  have d1 : d ≤ 0.5836 := fwd hd s c1 (by norm_num) (by norm_num)
  have e1 : e ≤ 0.424 := fwd he t d1 (by norm_num) (by norm_num)
  have f1 : f ≤ 0.254 := fwd hf u e1 (by norm_num) (by norm_num)
  have e0 : 0.4159 ≤ e := by
    by_contra! h
    nlinarith only [u,sq_nonneg (2*f-e),mul_pos (sub_pos.mpr h)
      (show 0 < 0.4159+e by linarith only [he])]
  have d0 : 0.5785 ≤ d := back he t (by norm_num) e0 (by norm_num) (by norm_num)
  have c0 : 0.6588 ≤ c := back hd s (by norm_num) d0 (by norm_num) (by norm_num)
  have b0 : 0.635 ≤ b := back hc (a := -(0.055*0.285)) (by linarith only [r])
    (by norm_num) c0 (by norm_num) (by norm_num)
  have a0 : 0.4743 ≤ a := back hb (a := -(0.34*0.30)) (by linarith only [q])
    (by norm_num) b0 (by norm_num) (by norm_num)
  exact ⟨a0,b0,c0,c1,d1,e1,f1⟩
#print axioms cap
#print axioms fwd
#print axioms back
#print axioms radii

noncomputable section
def τ (x : ℝ) := x/(1+x)
def gap (x y : ℝ) := τ y - τ x
def middle (x y z a b : ℝ) :=
  (a*gap y z+b*gap x y)/gap x z
def κ (p r s : ℝ) := 1 - (1-r/p)*(1-s/p)
def R3 : ℝ := 0.6633/0.945
def R4 : ℝ := 0.5836/1.19
def R5 : ℝ := 0.424/1.372
def R6 : ℝ := 0.254/1.465
def S4 := middle (-0.055) 0.19 0.372 R3 R5
def S5 := middle 0.19 0.372 0.465 R4 R6
def P1 : ℝ := 0.4743/0.36
def P2 : ℝ := 0.635/0.66
def P3 : ℝ := 0.6588/0.945

theorem caps :
    0 < S5 ∧ S5 < R5 ∧ R5 < S4 ∧ S4 < R4 ∧ R4 < P3 ∧ P3 < P2 ∧ P2 < P1 ∧
    κ P1 R4 S4 < 0.583 ∧ κ P1 R5 S5 < 0.390 ∧
    κ P2 R4 S4 < 0.735 ∧ κ P3 R4 S4 < 0.892 := by
  norm_num [κ,S4,S5,R3,R4,R5,R6,P1,P2,P3,middle,gap,τ]

def slab (u v a b d : ℝ) :=
  (v-u)*((3*u+v)*(1+u)^2*a + 2*(u+v)*(1+u)*(1+v)*(a-gap u v*d) +
    (u+3*v)*(1+v)^2*b)
def pre (u a : ℝ) := (6*u^2+8*u^3+3*u^4-1)*a
def total (a b c d e j k l m : ℝ) :=
  pre (-0.64) a + slab (-0.64) (-0.34) a b 0 + slab (-0.34) (-0.055) b c j +
  slab (-0.055) 0.19 c d k + slab 0.19 0.372 d e l + slab 0.372 0.465 e 0 m

theorem deficit {a b c d e j k l m : ℝ} (ha : 0 < a)
    (b2 : a-b = gap (-0.64) (-0.34)*j)
    (b3 : b-c = gap (-0.34) (-0.055)*(j+k))
    (b4 : c-d = gap (-0.055) 0.19*(k+l))
    (b5 : d-e = gap 0.19 0.372*(l+m))
    (p : d ≤ 0.583*a) (q : e ≤ 0.390*a)
    (r : d ≤ 0.735*(b-gap (-0.34) 0.19*j))
    (s : d ≤ 0.892*(c-gap (-0.055) 0.19*k)) :
    total a b c d e j k l m < -0.005*a := by
  unfold total pre slab
  unfold gap τ at *
  linarith only [ha,b2,b3,b4,b5,p,q,r,s]
#print axioms caps
#print axioms deficit

end

-- Rational control record. Indices 0 .. 5 are the six non-root levels.
def X : List ℚ := [-0.64,-0.34,-0.055,0.19,0.372,0.465]
def Y : List ℚ := [0.48,0.639,0.662,0.581,0.418,0.21]
def x (i : Nat) := X[i]?.getD 0
def y (i : Nat) := Y[i]?.getD 0
def u (i : Nat) := x i / (1+x i)
def rad (i : Nat) := y i / (1+x i)
def diff (i j : Nat) := u j-u i
def areaRow (v : ℚ) (i : Nat) :=
  [1,0.868,0.717,0.597,v,0][i]?.getD 0
def jet (v : ℚ) : Nat → ℚ
  | 0 => 0
  | i+1 => (areaRow v i-areaRow v (i+1))/diff i (i+1)-jet v i

def inc (v : ℚ) (i : Nat) :=
  let a := x i
  let b := x (i+1)
  (b-a)*((3*a+b)*(1+a)^2*areaRow v i +
  2*(a+b)*(1+a)*(1+b)*(areaRow v i-diff i (i+1)*jet v i) +
  (a+3*b)*(1+b)^2*areaRow v (i+1))
def value (v : ℚ) :=
  6*x 0^2+8*x 0^3+3*x 0^4-1 + ((List.range 5).map (inc v)).sum
def balance : ℚ := -value 0/(value 1-value 0)
def old (v : ℚ) (i j : Nat) : Bool :=
  let z := rad j/rad i
  let d := diff i j
  let k := z*(2-z)
  let m := min (areaRow v i-d*jet v i) (areaRow v j+d*jet v j)
  decide (areaRow v j ≤ k*m)
def perm (v : ℚ) (i : Nat) : Bool :=
  decide (0 ≤ jet v i ∧ 0 ≤ areaRow v i) &&
  (List.range 6).all (fun j => i ≥ j || old v i j)
theorem scalar :
    0.390 < balance ∧ balance < 0.391 ∧ value balance = 0 ∧
    (List.range 6).all (perm balance) = true ∧
    areaRow balance 3 > (583/1000:ℚ) := by decide +kernel

def cross (i : Nat) :=
  let j := i+1
  y j*(y i-y j)-x j*(x j-x i)
def drop (i : Nat) :=
  let j := i+1
  let a := if i=0 then -1 else x (i-1)
  let b := if i=0 then 0 else y (i-1)
  (y i-b)*(x j-x i)-(y j-y i)*(x i-a)
theorem chain :
    y 0^2=x 0*(-1-x 0) ∧
    (List.range 5).all (fun i => decide (cross i > (1:ℚ)/10000 ∧
      drop i > 0 ∧ x i < x (i+1))) = true := by decide +kernel
#print axioms scalar
#print axioms chain
end Section

