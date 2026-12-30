import ThabitRoughSmoothWindow

/-! A uniform reciprocal tail bound for the positive integers supported on two
and three. The bound is independent of both sides of the exponent rectangle. -/
namespace ThabitSmoothReciprocalTail
open Finset

def weight (B x : ℚ) := if B ≤ x then 1/x else 0

def row (B c : ℚ) (U : ℕ) := ∑ i ∈ range U, weight B (c*2^i)

def rectangle (B c : ℚ) (U V : ℕ) := ∑ j ∈ range V, row B (c*3^j) U

private theorem row_succ (B c : ℚ) (u : ℕ) :
    row B c (u+1)=row B (2*c) u+weight B c := by
  simp only [row, sum_range_succ',pow_succ,pow_zero,mul_one]
  congr 1
  apply sum_congr rfl
  intro i _
  ring_nf

private theorem rectangle_succ (B c : ℚ) (u v : ℕ) :
    rectangle B c u (v+1)=rectangle B (3*c) u v+row B c u := by
  simp only [rectangle,sum_range_succ',pow_succ,pow_zero,mul_one]
  congr 1
  apply sum_congr rfl
  intro i _
  ring_nf

private theorem row_raw (B : ℚ) {c : ℚ} (pos : 0<c) (u : ℕ) : row B c u ≤ 2/c := by
  induction u generalizing c with
  | zero => simp [row]; positivity
  | succ u ih =>
    rw [row_succ]
    have tail := ih (c:=2*c) (by positivity)
    have single : weight B c ≤ 1/c := by unfold weight; split <;> first | rfl | positivity
    calc _ ≤ 2/(2*c)+1/c := add_le_add tail single
         _ = _ := by field_simp; ring

private theorem row_cut {B c : ℚ} (bp : 0<B) (pos : 0<c) (u : ℕ) : row B c u ≤ 2/B := by
  induction u generalizing c with
  | zero => simp [row]; positivity
  | succ u ih =>
    by_cases big : B ≤ c
    · exact (row_raw B pos _).trans (div_le_div_of_nonneg_left (by decide) bp big)
    rw [row_succ,weight,if_neg big,add_zero]
    exact ih (by positivity)

private theorem rectangle_raw (B : ℚ) {c : ℚ} (pos : 0<c) (u v : ℕ) : rectangle B c u v ≤ 3/c := by
  induction v generalizing c with
  | zero => simp [rectangle]; positivity
  | succ v ih =>
    rw [rectangle_succ]
    calc _ ≤ 3/(3*c)+2/c := add_le_add (ih (by positivity)) (row_raw B pos u)
         _ = _ := by field_simp; ring

theorem tail {B c : ℚ} (bp : 0<B) (cp : 0<c) (h u v : ℕ) (cut : B ≤ c*3^h) :
    rectangle B c u v ≤ (2*h+3)/B := by
  induction h generalizing c v with
  | zero =>
    simp only [pow_zero,mul_one] at cut
    simpa using (rectangle_raw B cp u v).trans (div_le_div_of_nonneg_left (by decide) bp cut)
  | succ h ih =>
    cases v with
    | zero => simp [rectangle]; positivity
    | succ v =>
      rw [rectangle_succ]
      have next : B ≤ (3*c)*3^h := by rw [pow_succ] at cut; convert cut using 1; ring
      have t := ih (c:=3*c) (by positivity) v next
      calc _ ≤ (2*(h:ℚ)+3)/B + 2/B := add_le_add t (row_cut bp cp u)
           _ = _ := by push_cast; ring

#print axioms tail
end ThabitSmoothReciprocalTail
