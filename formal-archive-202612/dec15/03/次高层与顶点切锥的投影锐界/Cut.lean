import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace Cut
variable (M u d c : ℝ)

theorem formula (h : c*(M*u-d^2) = d^2*(M+u-2*d)) :
    (M+u+c)*(M*u-d^2) = (M+u)*M*u-2*d^3 ∧
    (u+c-2*d)*(M*u-d^2) = M*(u-d)^2 := by
  constructor <;> linarith

theorem cap (hd : 0 < d) (hu : d < u) (hM : u ≤ M)
    (h : c*(M*u-d^2) = d^2*(M+u-2*d)) :
    0 < c ∧ c < d ∧ c*(M*u) ≤ d^2*(M+u) ∧ 2*d ≤ u+c := by
  have hm : d < M := lt_of_lt_of_le hu hM
  have hden : 0 < M*u-d^2 := by nlinarith
  have hp : 0 < c := by
    apply pos_of_mul_pos_left _ hden.le
    rw [h]
    exact mul_pos (pow_pos hd 2) (by linarith)
  have hc : c < d := by
    apply lt_of_mul_lt_mul_right _ hden.le
    linarith [mul_pos hd (mul_pos (sub_pos.mpr hm) (sub_pos.mpr hu))]
  refine ⟨hp,hc,?_,?_⟩
  · linarith [mul_pos (sub_pos.mpr hc) (pow_pos hd 2), pow_pos hd 3]
  · apply le_of_mul_le_mul_right _ hden
    linarith [(formula M u d c h).2,
      mul_nonneg (show 0 ≤ M by linarith) (sq_nonneg (u-d))]

theorem increasing (v : ℝ) (hd : 0 < d) (hu : d < u) (hv : u ≤ v) (hm : v ≤ M) :
    (u-d)^2*(M*v-d^2) ≤ (v-d)^2*(M*u-d^2) := by
  have h : 0 ≤ (v-u)*(M*(u-d)*(v-d)+d*(M-d)*((v-d)+(u-d))) := by
    have hm' : 0 < M := by linarith
    have hu' : 0 < u-d := by linarith
    have hv' : 0 < v-d := by linarith
    have hd' : 0 < M-d := by linarith
    exact mul_nonneg (sub_nonneg.mpr hv) (add_nonneg
      (mul_nonneg (mul_nonneg hm'.le hu'.le) hv'.le)
      (mul_nonneg (mul_nonneg hd.le hd'.le) (add_nonneg hv'.le hu'.le)))
  linarith

theorem column (C : ℝ) :
    (M+3*d-C)*(M-d)+(3*d-C)*d = M*(M+2*d-C) := by ring

theorem wall (w z C : ℝ) :
    4*d*(1+w)*z^4/4-C*z^3/3 -
      (3*d-C)*z^3/3 = d*z^3*((1+w)*z-1) := by ring

theorem tail (S t : ℝ) :
    6*((4*(u*S+M*t)-(M+u+c)*(1+S+t))/12 +
         ((4*u-(M+u+c))+(4*M-(M+u+c)))*(1+S+t)/24) =
      2*u*S+2*M*t-c*(1+S+t) := by ring

theorem gain (A S t : ℝ) (hd : 0 ≤ d) (hs : 0 ≤ S) (ht : 0 ≤ t)
    (ha : d*(1+S) ≤ A) :
    A+3*d*t ≤ (A/(1+S)^3)*(1+S+t)^3 := by
  have h : 0 < 1+S := by linarith
  have hp : 0 ≤ A := le_trans (mul_nonneg hd h.le) ha
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (pow_pos h 3)).mpr
  linarith [mul_le_mul_of_nonneg_right ha (mul_nonneg ht (sq_nonneg (1+S))),
    mul_nonneg hp (mul_nonneg (sq_nonneg t) h.le), mul_nonneg hp (pow_nonneg ht 3)]

theorem corner (S t : ℝ) (hd : 0 < d) (hs : 0 ≤ S) (ht : 0 ≤ t)
    (hc : c ≤ d) (ha : d*(1+S) ≤ u*S) (hb : d*(1+t) ≤ M*t)
    (hct : c ≤ d*(S+t)) :
    (2*u*S-c*(1+S))/(1+S)^3 + (2*M*t-c*(1+t))/(1+t)^3 ≥
      (2*u*S+2*M*t-c*(1+S+t))/(1+S+t)^3 := by
  have f := gain d (2*u*S-c*(1+S)) S t hd.le hs ht (by nlinarith)
  have g := gain d (2*M*t-c*(1+t)) t S hd.le ht hs (by nlinarith)
  rw [show 1+t+S=1+S+t by ring] at g
  apply (div_le_iff₀ (pow_pos (by linarith : 0 < 1+S+t) 3)).mpr
  rw [add_mul]
  linarith [mul_nonneg hd.le hs,mul_nonneg hd.le ht]

theorem root (b m : ℝ) (hb : b ≤ 3/8) (hc : 0 < c)
    (h : 1+b+(b-m)+c ≤ 4*b) : 1/4 < m := by linarith

theorem probe :
    (1:ℝ)+1+((1/2)^2*(1+1-2*(1/2)))/(1*1-(1/2)^2)=7/3 ∧
    (7:ℝ)/3 < 1+1+1/2 := by norm_num

/- C. Mattioni, V14_integer.json, CC BY 4.0,
https://doi.org/10.5281/zenodo.24286668 .
These checks use the known volume centroid from RealCheck.lean.
They only test a slanted projection of the example. -/
abbrev Pt := Int × Int × Int
def v : Nat → Pt
  | 0 => (-4, 1000, -1)
  | 1 => (-477, 638, -3)
  | 2 => (-633, 344, -2)
  | 3 => (-657, 62, -4)
  | 4 => (-577, -182, 5)
  | 5 => (-432, -355, -11)
  | 6 => (-242, -454, 13)
  | 7 => (181, -490, -12)
  | 8 => (359, -426, 12)
  | 9 => (518, -295, -6)
  | 10 => (630, -103, 5)
  | 11 => (670, 128, 3)
  | 12 => (626, 374, 2)
  | _ => (474, 636, 2)

def s (i : Nat) := (v i).2.1 + 490
def f (i : Nat) := (v i).1-181 + 20*((v i).2.2 + 12)
def inner (i : Nat) := decide (36 ≤ s i ∧ s i ≤ 1490 ∧
    -593*s i ≤ 135*f i ∧ 64*f i ≤ 658*s i)
theorem witness :
    (List.range 14).filter (fun i => !inner i) = [7] ∧
    s 7 = 0 ∧ f 7 = 0 ∧ s 0 = 1490 ∧ s 6 = 36 ∧
    s 5 = 135 ∧ f 5 = -593 ∧ s 8 = 64 ∧ f 8 = 658 ∧
    4*((490:ℤ)*361755324+351349436)*(1490*64-36^2) >
      361755324*((1490+64)*(1490*64-36^2)+36^2*(1490+64-2*36)) := by
  decide +kernel

theorem prefixCost (r C B : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hd : d ≤ M) (hb : B ≤ 0) (hf : B+M+3*d-C ≤ 0) :
    B+M+3*d-C-(4*M-C)*r^3+3*(M-d)*r^4 ≤ 0 := by
  have h3 := pow_nonneg hr 3
  have hle : r^3 ≤ 1 := by simpa using pow_le_pow_left₀ hr hr1 3
  linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hle) hf,
    mul_nonpos_of_nonneg_of_nonpos h3 hb,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hd) h3) (sub_nonneg.mpr hr1)]

theorem allPositive :
    (1:ℝ)+1+((3/4)^2*(1+1-2*(3/4)))/(1*1-(3/4)^2)=37/14 ∧
    (4:ℝ)*(3/4)-37/14=5/14 ∧ (5:ℝ)/14 > 0 ∧
    (3:ℝ)*(3/4)-37/14 < 0 ∧ 1+2*(3/4:ℝ)-37/14 < 0 := by norm_num

#print axioms prefixCost
#print axioms allPositive
#print axioms formula
#print axioms cap
#print axioms increasing
#print axioms column
#print axioms wall
#print axioms tail
#print axioms gain
#print axioms corner
#print axioms root
#print axioms probe
#print axioms witness
end Cut
