import CubicInfluence
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Summable squared jumps with an explicit algebraic remainder. -/
noncomputable section
open Finset
namespace FairCube

def root (m : ℕ) : ℝ := (1/(m:ℝ)) ^ (↑(3:ℕ) : ℝ)⁻¹

theorem root_cube (m : ℕ) : (root m)^3 = 1/(m:ℝ) :=
  Real.rpow_inv_natCast_pow (by positivity) (by decide)

theorem root_nn (m : ℕ) : 0 ≤ root m := Real.rpow_nonneg (by positivity) _

theorem root_pos {m : ℕ} (hm : 0 < m) : 0 < root m :=
  Real.rpow_pos_of_pos (by positivity) _

theorem root_anti {m n : ℕ} (hm : 0 < m) (h : m ≤ n) : root n ≤ root m :=
  Real.rpow_le_rpow (by positivity)
    (one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr h)) (by positivity)

lemma cubic_step {m u v : ℝ} (hm : 0 < m) (hu : 0 < u) (hv : 0 ≤ v)
    (h : v ≤ u) (h₁ : (m-1)*u^3 = 1) (h₂ : m*v^3 = 1) :
    v^4 ≤ 3*(u-v) := by
  have ha : u^3-v^3 ≤ 3*(u-v)*u^2 := by
    have hh := mul_nonneg (sq_nonneg (u-v)) (by positivity : 0 ≤ 2*u+v)
    linarith only [hh]
  have hb : u ≤ 3*m*(u-v) := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hu)
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left ha hm.le]
  apply le_of_mul_le_mul_left _ hm
  linarith only [h,hb,congrArg (· * v) h₂]

theorem tail_step {m : ℕ} (hm : 1 < m) :
    (root m)^4 ≤ 3*(root (m-1)-root m) := by
  have h : 0 < m-1 := by omega
  apply cubic_step (m := (m:ℝ)) (by positivity) (root_pos h)
    (root_nn m) (root_anti h (by omega))
  · rw [root_cube,← Nat.cast_one (R := ℝ),← Nat.cast_sub (by omega : 1 ≤ m),
      Nat.cast_one]
    field_simp
  · rw [root_cube]
    field_simp

lemma cubic_square {m : ℕ} {z a : ℝ} (hm : 0 < m)
    (h : (m:ℝ)^2*z^3 ≤ 2^25*a^3) (hz : 0 ≤ z) :
    z^2 ≤ 2^17*(root m)^4*a^2 := by
  have hr := root_nn m
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
  rw [mul_pow,mul_pow,← pow_mul (root m),show (4:ℕ)*3=3*4 by decide,pow_mul (root m),root_cube]
  have hh := pow_le_pow_left₀ (by positivity) h 2
  field_simp
  linarith only [hh,show 0 ≤ a^6 by positivity]

def pen (T m : ℕ) := (2:ℝ)^17*3*(root T-root (max T m))

lemma pen_zero (T : ℕ) : pen T 0 = 0 := by simp [pen]

lemma pen_limit (T m : ℕ) : pen T m ≤ (2:ℝ)^17*3*root T := by
  unfold pen
  linarith only [root_nn (max T m)]

lemma pen_inc {T m : ℕ} (ht : 0 < T) (hm : T < m) :
    2^17*(root m)^4 ≤ pen T m-pen T (m-1) := by
  unfold pen
  rw [max_eq_right hm.le,max_eq_right (show T ≤ m-1 by omega)]
  linarith only [tail_step (by omega : 1 < m)]

lemma pen_pow (w : ℕ) : root (2^(3*w)) = 1/(2:ℝ)^w := by
  apply le_antisymm
  · apply (pow_le_pow_iff_left₀ (root_nn _) (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
    rw [root_cube,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow,← pow_mul,mul_comm w]
  · apply (pow_le_pow_iff_left₀ (by positivity) (root_nn _) (by decide : (3:ℕ) ≠ 0)).mp
    rw [root_cube,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow,← pow_mul,mul_comm w]

#print axioms cubic_square
#print axioms pen_inc
end FairCube
