import YangMillsPlaquetteCurvature

/-! Rational enclosures of the relative curvature at temporal couplings 1
and 2, expanding at zero spatial coupling. I_n is bounded by its first six
positive series terms and twice the first omitted term. -/
namespace YangMillsCurvatureBracket
open YangMillsPlaquetteCurvature

def term (x : ℚ) (n j : ℕ) : ℚ :=
  (x/2)^(2*j+n)/(Nat.factorial j * Nat.factorial (j+n) : ℕ)
def partialI (x : ℚ) (n : ℕ) := ∑ j ∈ Finset.range 6, term x n j
def upperI (x : ℚ) (n : ℕ) := partialI x n+2*term x n 6
def lowRatio (x : ℚ) (i j : ℕ) := partialI x i / upperI x j
def highRatio (x : ℚ) (i j : ℕ) := upperI x i / partialI x j
def C (u : ℚ) := (1+u)/(1-u)
def side (a b : ℚ) := C (a^2)/4+3*C (a^2*b)/4

/-- The triple is tA,t0,tS. Each component is increasing in its arguments
on the indicated ratio boxes, as certified by Cayley monotonicity. -/
def prices (a b c : ℚ) := (C (c^4),C (a^4),side a b)
def lower (x : ℚ) := prices (lowRatio x 2 1) (lowRatio x 3 1) (lowRatio x 3 2)
def upper (x : ℚ) := prices (highRatio x 2 1) (highRatio x 3 1) (highRatio x 3 2)

theorem ratios_below_one : ∀ x ∈ ([1,2] : List ℚ),
    0 < lowRatio x 2 1 ∧ highRatio x 2 1 < 1 ∧
    0 < lowRatio x 3 1 ∧ highRatio x 3 1 < 1 ∧
    0 < lowRatio x 3 2 ∧ highRatio x 3 2 < 1 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro x (rfl|rfl) <;> decide +kernel

theorem price_one :
    (upper 1).1 ≤ 1002/1000 ∧ 1006/1000 ≤ (lower 1).2.1 ∧
    (upper 1).2.2 ≤ 1035/1000 := by decide +kernel

theorem price_two :
    1018/1000 ≤ (lower 2).1 ∧ (upper 2).2.1 ≤ 1074/1000 ∧
    1153/1000 ≤ (lower 2).2.2 := by decide +kernel

theorem cayley_mono {x y : ℝ} (h : x ≤ y) (hy : y < 1) : cayley x ≤ cayley y := by
  unfold cayley
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith

theorem negative_at_one {tA t0 tS J : ℝ}
    (a : tA ≤ 1002/1000) (b : 1006/1000 ≤ t0) (c : tS ≤ 1035/1000)
    (j : 0 ≤ J) (j' : J ≤ 24) :
    (tA-2*t0+(tS-t0)*J)/4 < -(7/100:ℝ) := by
  have bound := mul_le_mul_of_nonneg_right (show tS-t0 ≤ 29/1000 by linarith) j
  linarith

theorem positive_at_two {tA t0 tS J : ℝ}
    (a : 1018/1000 ≤ tA) (b : t0 ≤ 1074/1000) (c : 1153/1000 ≤ tS)
    (j : 18 ≤ J) :
    (7/100:ℝ) < (tA-2*t0+(tS-t0)*J)/4 := by
  have bound := mul_le_mul_of_nonneg_right (show 79/1000 ≤ tS-t0 by linarith)
    (show 0 ≤ J by linarith)
  linarith

end YangMillsCurvatureBracket
