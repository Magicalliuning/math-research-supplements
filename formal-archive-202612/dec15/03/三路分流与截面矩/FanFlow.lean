import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
set_option maxHeartbeats 650000

namespace FanFlow

-- Taylor upper bound for cos(pi/k), k >= 7, using pi > 3.14.
def raw (k : ℕ) (b : ℚ) : Bool :=
  let x : ℚ := 314/(100*k)
  let t := 1-x^2/2+x^4/24
  decide (0 < t ∧ t^k < b)

theorem rawBounds :
    (125 : ℚ) < (64*(3469/10000 : ℚ)-11)^2 ∧
    raw 7 (484/1000) = true ∧ raw 8 (532/1000) = true ∧
    raw 9 (573/1000) = true ∧ raw 13 (69/100) = true := by decide +kernel

def T (x : ℚ) : ℕ → ℚ × ℚ
  | 0 => (1,x)
  | n+1 => let p := T x n; (p.2,2*x*p.2-p.1)
def line (j d : ℚ) (k : ℕ) (u t b : ℚ) : Bool :=
  let n := (1-d)^2+j^2
  let z := (T t k).1
  decide (u ≤ t ∧ t < 1 ∧ z < 0 ∧ z^2*n < (1-d)^2 ∧ n*t^(2*k) < (b+d)^2)
def slopes (j d t2 t3 t4 t5 t6 : ℚ) : Bool :=
  line j d 2 0 t2 0 && line j d 3 (1/2) t3 (1/8) &&
  line j d 4 (708/1000) t4 (1/4) && line j d 5 (81/100) t5 (3469/10000) &&
  line j d 6 (867/1000) t6 (422/1000)

theorem hingeBounds :
    slopes (2/10) (47/1000) (104/1000) (5585/10000) (74275/100000)
      (8327/10000) (8828/10000) = true ∧
    slopes (4/10) (108/1000) (21/100) (6164/10000) (7776/10000)
      (8557/10000) (899/1000) = true ∧
    slopes (6/10) (188/1000) (313/1000) (6712/10000) (8103/10000)
      (8771/10000) (9141/10000) = true := by decide +kernel

-- One fifth of the lower bound on four times the integrated hinge.
def p0 : ℚ := 73/100
def value (s : ℚ) := 27/320*(p0-s)^4/p0^3
def deriv (s : ℚ) := 27/320*((p0-s)/p0)^3*(1+3*s/p0)
def sum3 (f : ℚ → ℚ) := f (235/1000) + f (305/1000) + f (4/10)
def A0 := sum3 (fun s => value s - deriv s*p0)
def A1 := sum3 (fun s => deriv s*s)
def A2 := sum3 deriv

-- A quartic on the whole half-line. m escapes the square in the last test.
def branch (j d v n m : ℚ) : Bool :=
  let M := (3/8 + (v+1/(2*v))/4)*n
  let D := 1/8+1/(8*v)
  let U := -D*(1-d)-A1
  let V := D*j-A2
  let H := 403/1000+d+A0
  let A := 2*H-M+U
  let B := -2*V
  let C := H-M-U
  let E := A+2*H*m
  let F := C-H*m^2
  decide (0 < v ∧ 0 < n ∧ (1-d)^2+j^2 ≤ n^2 ∧ 0 < H ∧ 0 < C ∧
    ((0 < B ∧ A < 0 ∧ 0 < 27*H*B^2+4*A^3) ∨
    (0 < B ∧ A < 0 ∧ 0 ≤ m*A+B ∧ A^2 < 4*H*(C+B*m)) ∨
    (0 < E ∧ B^2 < 4*E*F)))

theorem branches :
    branch 0 0 (1/2) 1 0 = true ∧
    branch (2/10) (47/1000) (55/100) (974/1000) (1/4) = true ∧
    branch (4/10) (108/1000) (6/10) (978/1000) (1/5) = true ∧
    branch (6/10) (188/1000) (65/100) (101/100) (15/100) = true :=
  by decide +kernel

theorem quarticPos {H A B C m k : ℝ} (hk : 0 ≤ k) (hh : 0 < H) (hc : 0 < C)
    (h : (0 < B ∧ A < 0 ∧ 0 < 27*H*B^2+4*A^3) ∨
    (0 < B ∧ A < 0 ∧ 0 ≤ m*A+B ∧ A^2 < 4*H*(C+B*m)) ∨
    (0 < A+2*H*m ∧ B^2 < 4*(A+2*H*m)*(C-H*m^2))) :
    0 < H*k^4+A*k^2+B*k+C := by
  rcases h with ⟨hb,ha,hdisc⟩|⟨hb,ha,hm,hA⟩|⟨he,hf⟩
  · have hcu : 0 ≤ H*k^3+A*k+B := by
      by_contra! bad
      have hi : B < (-A)*k-H*k^3 := by linarith
      have hsq : B^2 < ((-A)*k-H*k^3)^2 := by nlinarith
      have hp : 0 ≤ 4*(-A)-3*H*k^2 := by
        have ht : H*k^2 < -A := by
          by_contra! hge
          linarith only [hi, hb, mul_le_mul_of_nonneg_right hge hk]
        linarith
      linarith only [hdisc, mul_lt_mul_of_pos_left hsq hh,
        mul_nonneg (sq_nonneg ((-A)-3*H*k^2)) hp]
    linarith only [hc, mul_nonneg hk hcu]
  · rcases le_total k m with hkm|hmk
    · have hu : 0 ≤ k*A+B := by nlinarith
      linarith only [hc, mul_nonneg hk hu, mul_nonneg hh.le (show 0 ≤ k^4 by positivity)]
    · by_contra! bad
      linarith only [hA, mul_nonpos_of_nonneg_of_nonpos hh.le bad,
        sq_nonneg (2*H*k^2+A), mul_le_mul_of_nonneg_left hmk (mul_pos hh hb).le]
  · have aux : 0 < (A+2*H*m)*k^2+B*k+(C-H*m^2) := by
      by_contra! bad
      linarith only [hf, mul_nonpos_of_nonneg_of_nonpos he.le bad,
        sq_nonneg (2*(A+2*H*m)*k+B)]
    linarith only [aux, mul_nonneg hh.le (sq_nonneg (k^2-m))]

-- Tangents in the two integrations, with all divisions cleared.
theorem inverseCube {z : ℝ} (hz : 0 ≤ z) : (4-3*z)*z^3 ≤ 1 := by
  linarith only [show 0 ≤ (z-1)^2*(3*z^2+2*z+1) by positivity]

theorem tangentFourth (u a : ℝ) : 4*a^3*u-3*a^4 ≤ u^4 := by
  linarith only [show 0 ≤ (u-a)^2*((u+a)^2+2*a^2) by positivity]

-- Exposed support of a four-factor angular product (after the second step).
theorem rootPrice {r K v Z A : ℝ} (hv : 0 < v)
    (hr : 0 < r) (hK : 0 < K) (ha : A^2 = r*K*(r*K+Z)/2) :
    (3*r*K+Z+4*A)/8 ≤
      (3/8+(v+1/(2*v))/4)*K*r + (1/8+1/(8*v))*Z := by
  have h : 0 ≤ (2*v^2+1)*(r*K)+Z-4*v*A := by
    have hp := mul_pos hr hK
    by_contra! bad
    linarith only [mul_neg_of_pos_of_neg hp bad, sq_nonneg (v*r*K-A),ha]
  field_simp
  linarith

theorem liftQuartic {H M U V r k : ℝ} (hh : 0 < H) (hr : 0 ≤ r)
    (hb : r*(1+k^2) ≤ 1)
    (hq : 0 < H*k^4+(2*H-M+U)*k^2-2*V*k+(H-M-U)) :
    M*r+U*(r*(1-k^2)/(1+k^2))+V*(2*r*k/(1+k^2)) < H := by
  have hd : 0 < 1+k^2 := by positivity
  field_simp
  have ha : r*((M+U)+(M-U)*k^2+2*V*k) < H*(1+k^2) := by
    rcases hr.eq_or_lt with he|hp
    · rw [← he,zero_mul]; positivity
    · linarith only [mul_pos hp hq, mul_le_mul_of_nonneg_left hb (mul_pos hh hd).le]
  linarith only [ha]

#print axioms inverseCube
#print axioms tangentFourth
#print axioms rootPrice
#print axioms liftQuartic
#print axioms rawBounds
#print axioms hingeBounds
#print axioms branches
#print axioms quarticPos

-- Rank layers of a 3-element volume incidence vector.
theorem gap {a b c W A B δ : ℝ}
    (hmin : a+b+c+δ ≤ W)
    (hmax : W ≤ 3*c+(a-b)*A+(b-c)*B) :
    δ ≤ (a-b)*(A-1)+(b-c)*(B-2) := by
  linarith

theorem overloaded {a b c A B δ : ℝ}
    (hab : b ≤ a) (hbc : c ≤ b) (hδ : 0 < δ)
    (hgap : δ ≤ (a-b)*(A-1)+(b-c)*(B-2)) :
    c < a ∧ (δ ≤ (a-c)*(A-1) ∨ δ ≤ (a-c)*(B-2)) := by
  constructor
  · by_contra! h
    have h1 : a = b := by linarith
    have h2 : c = b := by linarith
    rw [h1, h2] at hgap
    linarith
  · rcases le_total (A-1) (B-2) with h|h
    · right
      linarith only [hgap, mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hab)]
    · left
      linarith only [hgap, mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hbc)]

theorem faceBudget {a b c A B E F G P δ : ℝ}
    (hab : b ≤ a) (hbc : c ≤ b)
    (hgap : δ ≤ (a-b)*(A-1)+(b-c)*(B-2))
    (hA : A ≤ 1+E+F) (hB : B ≤ 2+G) (he : E ≤ P) (hf : F ≤ P) (hg : G ≤ P) :
    δ ≤ (a-b)*(E+F)+(b-c)*G ∧ δ ≤ (2*(a-b)+(b-c))*P := by
  have i : δ ≤ (a-b)*(E+F)+(b-c)*G := by
    linarith only [hgap, mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hab),
      mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hbc)]
  exact ⟨i, by linarith only [i, mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hab),
    mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hab),
    mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hbc)]⟩

#print axioms gap
#print axioms overloaded
#print axioms faceBudget
end FanFlow
