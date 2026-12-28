import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

namespace Gap57

theorem positive_clip (x : ℝ) (a : 0 ≤ x) (b : x ≤ 1) :
    (x-x^2)^2 ≤ x^2*(1-x) := by
  nlinarith [mul_nonneg (sq_nonneg x)
    (mul_nonneg a (sub_nonneg.mpr b))]

theorem clip_gap (q b N d m f err : ℝ) (hq : 0 < q)
    (hlo : -(d+N) ≤ err)
    (hid : f=b^2+(q-1)*b-2*(d+N)+err)
    (hhi : f ≤ (q*b-N)^2/q) :
    (q-1)*b*(1-b)+N*(2*b-N/q)+3*m ≤ 3*(d+N+m) := by
  have a : b^2+(q-1)*b-3*(d+N) ≤ (q*b-N)^2/q := by linarith
  have h := (le_div_iff₀ hq).mp a
  apply (mul_le_mul_iff_right₀ hq).mp
  field_simp
  linarith

theorem strict_negative (q b N : ℝ) (hq : 1 < q) (hb : 0 < b)
    (hn : 0 < N) (h : N ≤ (q-1)*b) :
    0 < N*(2*b-N/q) := by
  have hq' : 0 < q := by linarith
  have u : N/q < 2*b := (div_lt_iff₀ hq').mpr (by nlinarith)
  exact mul_pos hn (sub_pos.mpr u)

theorem translate (q b t : ℝ) (hq : 1 < q) :
    q^2*(q+1)*t/(3*(q-1))*((q-1)*b*t/(q*(q+1)))*
      ((q-1)*t*(1-b)/q^2) = (q-1)*b*(1-b)*t^3/(3*q) := by
  have h1 : q-1 ≠ 0 := by linarith
  have h0 : q ≠ 0 := by linarith
  have h2 : q+1 ≠ 0 := by linarith
  field_simp

theorem projection (b x : ℝ) (h : b ≤ 11/100)
    (hs : (x-b/26)^2 ≤ (7/26)*24*b*(1-b/26)) :
    x < 17/20 := by
  by_contra! u
  have a : (17/20-11/2600)^2 ≤ (x-b/26)^2 := by
    apply pow_le_pow_left₀ (by norm_num) (by linarith)
  nlinarith [sq_nonneg b]

theorem chord (x : ℝ) (l : 17/50 ≤ x) (u : x ≤ 17/20) :
    6*(11/100)^2 < (x-1/400)^2*(1-x) := by
  have a := mul_nonneg (mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr u))
    (show 0 ≤ x+17/50+17/20-1-2/400 by linarith)
  linarith

theorem small (b x : ℝ) (h0 : 0 ≤ b) (h : b ≤ 11/100)
    (u : x ≤ 17/20) (w : (x-b/50)^2*(1-x) ≤ 6*b^2) :
    x < 17/50 := by
  by_contra! l
  have a : (x-1/400)^2 ≤ (x-b/50)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have d := mul_le_mul_of_nonneg_right a (show 0 ≤ 1-x by linarith)
  have f := pow_le_pow_left₀ h0 h 2
  linarith [chord x l u]

theorem scale (b t : ℝ) (h : 1/26 ≤ t) :
    (24*b/50)^2/t ≤ 6*b^2 := by
  apply (div_le_iff₀ (by linarith : 0 < t)).mpr
  nlinarith [mul_nonneg (sq_nonneg b) (sub_nonneg.mpr h), sq_nonneg b]

theorem endpoint (b t v : ℝ) (ht : 1/26 ≤ t) (hb : 0 < b) (hu : b ≤ 11/100)
    (lo : (33/50)*24*b*t^3/25 ≤ v)
    (hi : v ≤ 24*23*(b*t/50)^2) : False := by
  have a : 0 < b*t^2*(66*t-23*b) :=
    mul_pos (mul_pos hb (pow_pos (show 0 < t by linarith) _)) (by linarith)
  linarith

#print axioms positive_clip
#print axioms clip_gap
#print axioms strict_negative
#print axioms translate
#print axioms projection
#print axioms chord
#print axioms small
#print axioms scale
#print axioms endpoint
end Gap57
