import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
namespace Twin
set_option maxHeartbeats 1400000
noncomputable section

-- In a unit-height triangular tent of peak u, X,A,B are the widths at x,a,b.
-- Two possible choices of ends minimize/maximize the slope of the chord.
theorem chord {h a b u x A B X : ℝ}
    (hh : 0 ≤ h) (ha : h ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hx : h ≤ x) (hx1 : x ≤ 1)
    (Au : u*A ≤ a) (Bu : (1-u)*B ≤ 1-b) (ub : u*B ≤ b)
    (Xu : u*X ≤ x) (Xd : (1-u)*X ≤ 1-x)
    (A1 : A ≤ 1) (B1 : B ≤ 1) (X1 : X ≤ 1)
    (X0 : 0 ≤ X) :
    max u b * ((b-a)*X+(x-h)*A) ≤ b-a*h ∧
    max u b * ((b-a)*X+(1-x)*B) ≤ b-a*h := by
  have a0 := hh.trans ha
  have b0 := a0.trans hab
  have diff := sub_nonneg.mpr hab
  rcases le_total b u with hbu|hub
  · rw [max_eq_left hbu]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left Xu diff,
        mul_le_mul_of_nonneg_left Au (sub_nonneg.mpr hx),
        mul_le_mul_of_nonneg_left hx1 b0]
    · linarith only [mul_le_mul_of_nonneg_left Xu diff,
        mul_le_mul_of_nonneg_left ub (sub_nonneg.mpr hx1),
        mul_le_mul_of_nonneg_left hx a0]
  · rw [max_eq_right hub]
    constructor
    · have line : (b-a)*X+x*A ≤ 1 := by
        linarith only [mul_le_mul_of_nonneg_right Au X0,
          mul_le_mul_of_nonneg_left A1 (sub_nonneg.mpr Xu),
          mul_le_mul_of_nonneg_right hb X0, Xd]
      rcases le_total a (b*A) with h1 | h1
      · linarith only [mul_le_mul_of_nonneg_left line b0, mul_le_mul_of_nonneg_left h1 hh]
      · have aux : (b-a)*X+(x-h)*A ≤ (b-a)+(x-h)*A := by
          linarith only [mul_le_mul_of_nonneg_left X1 diff]
        linarith only [mul_le_mul_of_nonneg_left aux b0,
          mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hx),
          mul_le_mul_of_nonneg_left hx1 a0, mul_le_mul_of_nonneg_left hb diff]
    · have aux : (b-a)*X+(1-x)*B ≤ 1-x+(u-a)*X := by
        linarith only [mul_le_mul_of_nonneg_right Bu X0,
          mul_le_mul_of_nonneg_right Xd (sub_nonneg.mpr B1)]
      linarith only [mul_le_mul_of_nonneg_left aux b0, mul_le_mul_of_nonneg_left Xu diff,
        mul_le_mul_of_nonneg_right hub (mul_nonneg a0 X0), mul_le_mul_of_nonneg_left hx a0]

theorem side {k x y h m A B X z w C : ℝ}
    (hk : 0 ≤ k) (hy : h ≤ y) (hy1 : y ≤ 1)
    (hw : 0 ≤ w) (hz : z ≤ X)
    (hlo : -A ≤ m) (hhi : m ≤ B)
    (hl : k*X+(x-h)*A ≤ C) (hr : k*X+(1-x)*B ≤ C)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    k*(z-w)-m*(x-y) ≤ C := by
  have h0 : k*(z-w) ≤ k*X := mul_le_mul_of_nonneg_left (by linarith) hk
  rcases le_total x y with p|p
  · linarith only [h0,hr,mul_le_mul_of_nonneg_left hhi (sub_nonneg.mpr p),
      mul_le_mul_of_nonneg_right hy1 hB]
  · linarith only [h0,hl,mul_le_mul_of_nonneg_left hlo (sub_nonneg.mpr p),
      mul_le_mul_of_nonneg_right hy hA]

-- Prism cap extra determinant over one edge.
theorem edge {q a b c i j : ℝ} (ha : q ≤ a) (hb : a ≤ b)
    (hq : 0 ≤ q) (hi : i ≤ c) :
    max 0 ((b-q)*(1+a)*(i-c)-(a-q)*(1+b)*(j-c)) ≤
      (a-q)*(1+b)*max 0 (i-j) := by
  have h : 0 ≤ (a-q)*(1+b) := mul_nonneg (by linarith) (by linarith)
  apply max_le
  · exact mul_nonneg h (le_max_left _ _)
  · linarith only [mul_le_mul_of_nonneg_left (le_max_right 0 (i-j)) h,
      mul_le_mul_of_nonneg_left hi (mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 1+q by linarith))]

-- Twice the strip integral is bounded by 1-h^2/max u b.
theorem strip {h u b : ℝ} (hh : 0 ≤ h) (hb : h ≤ b) (hb1 : b ≤ 1)
    (hu : u ≤ h) : b*(1-h)^2 ≤ (1-u)*(b-h^2) := by
  have p : 0 ≤ b-h^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right hu p,
    mul_nonneg (mul_nonneg hh (sub_nonneg.mpr hb)) (show 0 ≤ 1-h by linarith)]

-- Joint area and chord budget.  Coefficients > 0 have been rounded up.
theorem combined {h a b v m s : ℝ} (hv : 0 < v) (h1 : v ≤ 1)
    (hm : v*m ≤ b-a*h) (hs : v*s ≤ v-h^2)
    (r : 0.742 ≤ h) (d : 0.838 * b ≤ h) (j : 0.9 * b ≤ a) (hh : h ≤ 1) :
    0.2*s + 0.2225*m < 0.156 := by
  have r0 : 0 ≤ h := by linarith
  have key : 0.838*(b-a*h) ≤ h*(1-0.9*h) := by
    linarith only [mul_le_mul_of_nonneg_right j r0,
      mul_le_mul_of_nonneg_right d (show 0 ≤ 1-0.9*h by linarith)]
  have g : h*(1-0.9*h) ≤ 0.742*(1-0.9*0.742) := by nlinarith
  have p : (0.742:ℝ)^2 ≤ h^2 := by nlinarith
  apply lt_of_mul_lt_mul_left _ hv.le
  linarith only [hs,hm,key,g,p,h1]

theorem stripBoth {A M h v L J : ℝ} (hv : 0 < v)
    (h1 : v ≤ 1) (hb : 0 < h) (h2 : h ≤ v)
    (ha : v*A ≤ v-L) (hm : v*M ≤ J) :
    A + M ≤ max (1+((J-L)/h)) (1+(J-L)) := by
  rcases le_total L J with p|p
  · apply le_trans _ (le_max_left _ _)
    rw [← sub_le_iff_le_add', le_div_iff₀ hb]
    apply le_of_mul_le_mul_left _ hv
    linarith only [mul_le_mul_of_nonneg_left (add_le_add ha hm) hb.le,
      mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr p)]
  · apply le_trans _ (le_max_right _ _)
    apply le_of_mul_le_mul_left _ hv
    linarith only [ha,hm,mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr p)]

theorem ratios {p D a b h : ℝ}
    (p0 : 1.731 ≤ p) (d0 : 0 < D) (d1 : D ≤ p+0.2271)
    (g : h*D = p-0.2779) (lo : p-0.172 ≤ a*D) (hi : b*D ≤ p+0.001) :
    0.742 ≤ h ∧ 0.838*b ≤ h ∧ 0.9*b ≤ a := by
  refine ⟨?_,?_,?_⟩ <;> apply le_of_mul_le_mul_right _ d0 <;> linarith

theorem sector {p : ℝ} (p0 : 1.731 ≤ p) :
    0.753*(p+0.709*0.2779) ≤ p-0.2779 ∧
    (0.2+0.2225)*(1-(0.753:ℝ)^2) < 0.184 := by constructor <;> linarith

theorem geometry {p t v z : ℝ}
    (hv : 0.86599 ≤ v) (hv' : v ≤ 0.86606)
    (hz : 0.49997 ≤ z) (hz' : z ≤ 0.50003)
    (ht : (1-0.000000001)*v*v ≤ t) (ht' : t ≤ v*v)
    (hp : (1-0.000000001)*v*z ≤ p*(1-t)) :
    0 < t ∧ t ≤ 0.7506 ∧ 1.731 ≤ p ∧
    0.243 < (27/64-(0.0000000001:ℝ))*z/v ∧
    27/64*z/v ≤ 0.24365 := by
  have low : 0.7499 ≤ t := by nlinarith
  have high : t ≤ 0.7506 := by nlinarith
  refine ⟨by linarith, high, ?_, ?_, ?_⟩
  · apply le_of_mul_le_mul_right _ (show 0 < 1-t by linarith)
    nlinarith
  · rw [lt_div_iff₀ (by linarith : 0 < v)]
    linarith
  · rw [div_le_iff₀ (by linarith : 0 < v)]
    linarith

theorem tandem {r s y a b : ℝ}
    (hr : 0.243 < r) (hr' : r ≤ 0.24365)
    (ha : a ≤ 27/64) (hb : 27/64 - 0.0000000001 ≤ b)
    (hy : y ≤ s) (block : b^2+s^2 ≤ a*b+r*y) :
    s < 0.2437 ∧ -0.00001 ≤ y := by
  have hh : b^2-a*b ≥ -0.00000000005 := by nlinarith
  constructor
  · by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left hy (by linarith : 0 ≤ r)]
  · by_contra! h
    nlinarith

end

def S : Nat := 100000
def up (n d : Nat) := (n+d-1)/d
def sq (n : Nat) := Nat.sqrt n+1
def cmp (u D : Nat) (q : Int) : Bool :=
  let t : Int := 16*(u:Int)^5-20*(u:Int)^3*S^2+5*(u:Int)*S^4
  if q < 0 then t ≥ 0 || t.natAbs^2*D ≤ q.natAbs^2*S^8
  else t ≥ 0 && q.natAbs^2*S^8 ≤ t.natAbs^2*D
def invert (D : Nat) (q : Int) (l u : Nat) : Nat → Nat
  | 0 => u
  | n+1 =>
    let m := (l+u)/2
    if cmp m D q then invert D q l m n else invert D q m u n
def cap (l h m n : Nat) :=
  let D := m*m+n*n
  let q : Int := (n:Int)*(sq (S^2-l^2))-(m:Int)*l
  let u := invert D q 80902 S 15
  up (h*u^5*sq (D*S^2)) ((max n 1)*S^6)


theorem slopes :
    cap S S 173 100 ≤ 97380 ∧ cap S S 230 100 ≤ 114240 ∧
    cap S S 400 100 ≤ 169220 ∧ 5*S^2 < (4*80902-S)^2 ∧
    11*S+5*223607 < 64*34660 ∧ 5*S^2 < (223607:Nat)^2 := by decide +kernel

def W (z : ℚ) := 6*z^2+8*z^3+3*z^4
def E (z : ℚ) := 4*z^3+3*z^4
def q : ℚ := 3466/10000
def top : ℚ := 422/1000
def t : ℚ := 7506/10000
def p : ℚ := 1731/1000
def r (z : ℚ) : ℚ := 9738/10000-(9738/10000+173/100)*z
def dn (z : ℚ) : ℚ := 11424/10000-(11424/10000+23/10)*z
def bot (z : ℚ) : ℚ := 16922/10000-(16922/10000+4)*z
def slope (z : ℚ) := z/(1+z)
def mid := (E q-E (t/3))/(W q-W (t/3))
def gain (l : ℚ) := (W q-W (t/3))*((p-r mid)/(p+l))^2

theorem errors :
    (86599:ℚ)/100000 < 86602/100000 ∧
    (86602:ℚ)^2 < 3*100000^2/4 ∧ (86603:ℚ)^2 > 3*100000^2/4 ∧
    (1:ℚ)/10^10/(27/64-1/10^10) < 1/4/10^9 ∧
    (1:ℚ)/4/10^9 < (3/10^5)^2/2 ∧
    (1:ℚ)/4/10^9 < 57/100*(499/1000)^2*(1/10000)^2/2 ∧
    (2437:ℚ)/10000*(1/10000) < 1/1000-1/100000 ∧
    (2437:ℚ)/10000/(1+27/64-1/10^10) < 172/1000 ∧
    (2437:ℚ)/10000+173/100*top < 9738/10000 ∧
    1/1000+23/10*top < 11424/10000 ∧
    1/1000+4*top < 16922/10000 ∧
    1/2 < ((709:ℚ)/1000)^2 := by decide +kernel

theorem numerical :
    0 < t/3 ∧ t/3 < q ∧ q < 27/64-1/10^10 ∧
    (top-q)*(3*q+top)*(1+q)^2 < 2/10 ∧
    (top-q)*(1+q)*(1+top)*(2*q+2*top) < 2225/10000 ∧
    0 < r (slope q) ∧ r (slope q) < 2779/10000 ∧
    0 < bot (slope q) ∧ bot (slope q) < 2271/10000 ∧
    0 < dn (slope q) ∧ 9738/10000 < p ∧
    W (t/3) < 999/1000 ∧ W q - gain (dn mid) + 156/1000 < 999/1000 ∧
    W q - gain (709/1000*r mid) + 184/1000 < 999/1000 := by decide +kernel
#print axioms chord
#print axioms side
#print axioms edge
#print axioms strip
#print axioms combined
#print axioms stripBoth
#print axioms ratios
#print axioms sector
#print axioms geometry
#print axioms tandem
#print axioms slopes
#print axioms errors
#print axioms numerical
end Twin
