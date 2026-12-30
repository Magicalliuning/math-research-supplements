import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! All counts are on two independent bits per site. A link (false) uses
one bit and ignores the other. A break (true) uses both to reach the root. -/
namespace OMA.S_half_connected_spanning_subgraphs.Twist
open Matrix
abbrev M := Matrix (Fin 2) (Fin 2) ℤ
def link : M := !![2,2; 0,2]
def cut : M := !![3,0; 1,0]
def wheel (w : List Bool) : M := (w.map fun b => if b then cut else link).prod

/-- k links between successive breaks. The segment has k+2 significant
bits, of which at most one may vanish. The other k bits are free. -/
def segment (k : ℕ) : ℤ := (k+3 : ℤ) * 2^k

def linear (k : ℕ) : List Bool → ℤ
  | [] => segment k
  | false :: w => linear (k+1) w
  | true :: w => segment k * linear 0 w

def circular (k : ℕ) : List Bool → ℤ
  | [] => 0
  | false :: w => circular (k+1) w
  | true :: w => linear 0 (w ++ List.replicate k false)

def count (w : List Bool) : ℤ := circular 0 w

@[simp] lemma wheel_nil : wheel [] = 1 := by simp [wheel]
@[simp] lemma wheel_false (w : List Bool) : wheel (false :: w) = link * wheel w := by
  simp [wheel]
@[simp] lemma wheel_true (w : List Bool) : wheel (true :: w) = cut * wheel w := by
  simp [wheel]
lemma wheel_rotate (w : List Bool) (k : ℕ) :
    wheel (w ++ List.replicate k false) = wheel w * link^k := by simp [wheel]

theorem link_power (k : ℕ) :
    link^k = !![2^k,(k:ℤ)*2^k; 0,2^k] := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ,ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [link,Matrix.mul_apply,Fin.sum_univ_two,pow_succ]
    ring

theorem segment_trace (k : ℕ) : (link^k * cut).trace = segment k := by
  rw [link_power]
  simp [Matrix.trace_fin_two, cut, segment]
  ring

lemma break_trace (A B : M) :
    (A * cut * B * cut).trace = (A * cut).trace * (B * cut).trace := by
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, cut]
  ring

lemma linear_trace (k : ℕ) (w : List Bool) :
    (link^k * wheel w * cut).trace = linear k w := by
  induction w generalizing k with
  | nil => simp [linear,segment_trace]
  | cons b w ih =>
    cases b with
    | false => rw [wheel_false,← mul_assoc,← pow_succ,linear,ih]
    | true =>
      rw [wheel_true,← mul_assoc,break_trace,segment_trace,linear]
      simpa using congrArg (segment k * ·) (ih 0)

theorem circular_trace (k : ℕ) (w : List Bool) :
    (link^k * wheel w).trace = circular k w +
      if true ∈ w then 0 else 2^(k+w.length+1) := by
  induction w generalizing k with
  | nil => simp [circular,link_power,Matrix.trace_fin_two,pow_succ]; ring
  | cons b w ih =>
    cases b with
    | false =>
      rw [wheel_false,← mul_assoc,← pow_succ,ih,circular]
      simp [Nat.add_comm,Nat.add_left_comm]
    | true =>
      rw [wheel_true,← mul_assoc,Matrix.trace_mul_comm,circular,← linear_trace,wheel_rotate]
      simp [mul_assoc]

theorem count_trace (w : List Bool) :
    (wheel w).trace = count w + if true ∈ w then 0 else 2^(w.length+1) := by
  simpa [count] using circular_trace 0 w

theorem signed_power (n : ℕ) : (link-cut)^(n+1) = link-cut := by
  have eq : (link-cut)*(link-cut) = link-cut := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [link,cut,Matrix.mul_apply,Fin.sum_univ_two]
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,ih,eq]

#print axioms segment_trace
#print axioms circular_trace
#print axioms count_trace
#print axioms signed_power
end OMA.S_half_connected_spanning_subgraphs.Twist
